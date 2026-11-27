// Tokyo Builder (Phase 2L) — place houses and parts from the verified Building A catalog onto an empty lot.
// Geometry comes from catalog/building-a-catalog.glb (exported only after the 1:1 rebuild test passed); materials are
// re-bound to the original LittlestTokyo.glb materials via their source mesh, so textures and outlines stay untouched.
(()=>{
'use strict';
const {surfacePlacement,snapToGrid,validateLayout,rotationToFace,snapFootprint,trackStep,trackNeighbours,trackPath,trackStroke,trackCorners,cornerCurve,cellCenter,cellAt,TRACK_GRID,clipSoupXZ}=Phase2Core;
const MODEL_URL='https://cdn.jsdelivr.net/gh/mrdoob/three.js@r128/examples/models/gltf/LittlestTokyo.glb';
const DRACO_PATH='https://cdn.jsdelivr.net/npm/three@0.128.0/examples/js/libs/draco/gltf/';
const CATALOG_URL='catalog/tokyo-catalog.glb';
const ORIGINAL_MODE=new URLSearchParams(location.search).get('mode')==='original';
const AUTOSAVE_KEY=ORIGINAL_MODE?'tokyoBuilder.original.v1':'tokyoBuilder.layout.v1';
const GROUND_GRID=10;
const HOUSE_SNAP=40;          // houses closer than this to another house's wall click onto it
const TILE=40;                // street tile size (world units); layouts before tileSize was saved used 20
// street grid origin: the original street slab ends at x=185 / z=250, so those are tile edges → drawn street meets it
const TILE_OX=25, TILE_OZ=10;
const tileCenter=(ix,iz)=>[TILE_OX+ix*TILE+TILE/2, TILE_OZ+iz*TILE+TILE/2];
const tileAt=(x,z)=>[Math.floor((x-TILE_OX)/TILE),Math.floor((z-TILE_OZ)/TILE)];
const CATEGORY_CZ={shell:'stavba',window:'okna',door:'dveře',shopfront:'výlohy',balcony:'balkony',railing:'zábradlí',awning:'markýzy',
  sign:'cedule',light:'světla',ac:'klimatizace',pipe:'trubky a kabely',roofprop:'na střechu',plant:'rostliny',road:'silnice',decal:'šmouhy',stairs:'schody',whole_object:'předměty'};
const $=id=>document.getElementById(id);
const HOUSE_CZ={PINK_TOWER:['Dům 1887','cedule 海洋, mince 1887, zahrádka na střeše'],ROOF_TOWER:['Dům s kočkou','cedule 山の男, kočka na střeše, červená střecha'],
  CORRUGATED:['Rybí dům','cedule おいしい魚, vlnitý plech, dřevěné dveře'],GREEN_GLASS:['Zelený dům s pandou','velká panda 興, modrá markýza, kolo na zdi'],GABLE_TOWER:['Nástavba se štítem','v originále stojí NA STŘEŠE domu 1887 – polož ji na střechu']};
const houseName=n=>HOUSE_CZ[n]?.[0]||n;
const MODE_CZ={raw:'úplně holý',turnkey:'na klíč',full:'celý',bare:'holý'};


let scene,camera,renderer,controls,ground,placedRoot,tilesRoot,polesRoot,tileGhost;
const tiles=new Map();        // "ix,iz" → {type, mesh}   road / sidewalk on the 20-grid
const tracks=new Map();       // "cx,cz" → mesh            tram track cells on the 120-grid
const assets=new Map();      // id → catalog node (pivot = bottom centre, at origin)
const houses=new Map();      // name → {name, incomplete, shell:[id], details:[id]}
let tool=null;               // {kind:'asset'|'house', id, mode, ghost, rotation}
let selected=null, selectionBox=null;
const undoStack=[], redoStack=[];
// every new action clears the redo history (as in any editor)
function pushUndo(a){ undoStack.push(a); redoStack.length=0; }
const thumbCache=new Map();

// ---------- loading ----------
function loadGLB(url,draco){
  return new Promise((res,rej)=>{
    const loader=new THREE.GLTFLoader();
    if(draco){ const d=new THREE.DRACOLoader(); d.setDecoderPath(DRACO_PATH); loader.setDRACOLoader(d); }
    loader.load(url,res,undefined,rej);
  });
}
// Parts reference their material as "mesh:<source mesh name>" (see phase2-catalog.js).
function materialLibrary(root){
  const byKey=new Map();
  root.traverse(o=>{ if(o.isMesh) byKey.set('mesh:'+o.name,o.material); });
  return byKey;
}
let partNames={};   // asset id → [Czech name, group override] (part-names.json, reviewed on renders)
async function loadEverything(){
  try{ partNames=(await (await fetch('part-names.json')).json()).names||{}; }catch(e){ console.warn('part names missing',e); }
  const [source,catalog]=await Promise.all([loadGLB(MODEL_URL,true),loadGLB(CATALOG_URL+'?'+Date.now(),false)]);
  const library=materialLibrary(source.scene);
  initAnimationSource(source);
  const lib=catalog.scene.getObjectByName('BUILDING_A_CATALOG');
  if(!lib) throw new Error('V katalogu chybí BUILDING_A_CATALOG');
  for(const h of lib.userData.houses||[]) houses.set(h.name,h);
  for(const node of [...lib.children]){
    node.traverse(x=>{
      if(!x.isMesh) return;
      const mt=library.get(x.material.name);
      if(!mt) throw new Error(`Materiál ${x.material.name} chybí v LittlestTokyo.glb`);
      x.material.dispose(); x.material=mt;
      x.userData.isOutline=/outline/.test(x.name);
    });
    node.position.set(0,0,0); node.updateMatrixWorld(true);
    assets.set(node.name,node);
  }
  if(!houses.size) throw new Error('Katalog nezná domy — v hlavní appce nejdřív ROZDĚLIT NA DOMY a ULOŽIT KATALOG PRO BUILDER');
}

// ---------- prefabs ----------
function originOf(id){ return new THREE.Vector3(...assets.get(id).userData.origin); }
// A house prefab keeps every asset at its original offset from the house pivot (bottom centre of its shell).
// Where the house stood in the original model (bottom centre of its structure).
function housePivot(name){
  const h=houses.get(name), box=new THREE.Box3();
  for(const id of h.shell){ const n=assets.get(id), o=originOf(id), s=n.userData.size; box.expandByPoint(new THREE.Vector3(o.x-s[0]/2,o.y,o.z-s[2]/2)); box.expandByPoint(new THREE.Vector3(o.x+s[0]/2,o.y+s[1],o.z+s[2]/2)); }
  return new THREE.Vector3((box.min.x+box.max.x)/2,box.min.y,(box.min.z+box.max.z)/2);
}
// Three finishes of every house:
//   raw     = úplně holý: only the big wall volumes (no eaves, ledges, roof tiles, posts, windows…)
//   turnkey = na klíč: the whole structure + windows, doors, shop windows, railings, awnings, stairs
//   full    = celý: everything incl. signs, lights, AC units, pipes, plants, crates
//   bare    = older saves: the whole structure (= turnkey without openings)
const TURNKEY_CATS=['window','door','shopfront','railing','awning','stairs'];
function houseIds(name,mode){
  const h=houses.get(name);
  if(mode==='full') return [...h.shell,...h.details];
  if(mode==='turnkey') return [...h.shell,...h.details.filter(id=>TURNKEY_CATS.includes(assets.get(id).userData.category))];
  if(mode==='raw'){
    const d=id=>Math.hypot(...assets.get(id).userData.size), big=Math.max(...h.shell.map(d));
    // wall volumes: large and not flat (roof sheets, ledges and beams are thin in one direction)
    return h.shell.filter(id=>{ const s=[...assets.get(id).userData.size].sort((a,b)=>b-a); return d(id)>=0.3*big && s[2]>=0.12*s[0]; });
  }
  return h.shell;
}
// expanded = the house group holds only its structure; every detail (sign, lamp, plant…) is a separate child item,
// so it can be grabbed and moved on its own and still travels with the house.
function makeHouse(name,mode,tint,expanded){
  const h=houses.get(name), ids=expanded?houseIds(name,mode==='raw'?'raw':'bare'):houseIds(name,mode);
  const pivot=housePivot(name);
  const g=new THREE.Group(); g.name=`${name}_${mode}`;
  for(const id of ids){ const c=assets.get(id).clone(); c.position.copy(originOf(id)).sub(pivot); g.add(c); }
  g.userData={kind:'house',house:name,mode,expanded:!!expanded};
  if(tint){                                  // facade colour: only the wall volumes, roofs/ledges/windows keep their look
    const walls=new Set(houseIds(name,'raw')), col=new THREE.Color(tint).convertSRGBToLinear();
    for(const c of g.children) if(walls.has(c.name)) c.traverse(o=>{ if(o.isMesh&&!o.userData.isOutline){ o.material=o.material.clone(); o.material.color.copy(col); } });
    g.userData.tint=tint;
  }
  return g;
}
function makeAsset(id){
  const c=assets.get(id).clone();
  const g=new THREE.Group(); g.name=id; g.add(c);
  g.userData={kind:'asset',asset:id,category:c.userData.category,attach:c.userData.attach};
  return g;
}
function makeItem(it){ return it.house?makeHouse(it.house,it.mode,it.tint,it.expanded):it.custom?makeCustomHouse(it.custom):makeAsset(it.asset); }
// ---------- player-designed houses (Phase 2R) ----------
// A house the player shapes: footprint polygon (Phase2Core.customFootprint) extruded floor by floor, with the look of
// the diorama — a darker plinth, a cornice at every floor line, a roof (flat with parapet, pyramid or gable) and the
// black ink outline of LittlestTokyo (inverted hull, like the model's 'outline' meshes). Parts from the catalog snap to
// its walls exactly as on the original houses.
const FLOOR_H=56;
let customParams={shape:'rect',w:160,d:130,floors:3,color:'#e9c9b5',roof:'flat',roofColor:'#8f5a4a',wallTex:'plaster',roofTex:'redtile'};
try{ Object.assign(customParams,JSON.parse(localStorage.getItem('tokyoBuilder.custom')||'{}')); }catch{}
// Textures cut from the ORIGINAL LittlestTokyo atlas: [asset whose biggest face shows it, UV box, size of one repeat]
const WALL_TEX={color:['barva'], plaster:['omítka','ASSET_1307',[0.1694,0.8599,0.2514,0.9544],120], tiles:['kachličky','ASSET_135',[0.7751,0.7369,0.8846,0.8365],70],
  brick:['cihly','ASSET_241',[0.4789,0.7453,0.642,0.8934],110], corrugated:['vlnitý plech','ASSET_134',[0.004,0.4989,0.1119,0.6877],60],
  mosaic:['mozaika','ASSET_267',[0.2807,0.3722,0.3079,0.4237],50], wood:['dřevo','ASSET_1147',[0.8259,0.1281,0.8451,0.14],60], panel:['zelené panely','ASSET_1292',[0.4053,0.2024,0.4522,0.2091],90]};
const ROOF_TEX={color:['barva'], redtile:['červené tašky','ASSET_1334',[0.3877,0.6867,0.4739,0.7127],60], greentile:['zelené tašky','ASSET_1251',[0.929,0.5922,0.944,0.5989],60],
  concrete:['beton','ASSET_1268',[0.888,0.8474,0.9424,0.8984],90]};
const texCache=new Map();
function atlasTexture(def){
  const [,id,uv,size]=def||[]; if(!id) return null;
  if(texCache.has(id)) return texCache.get(id);
  let mat=null, area=0; const a=new THREE.Vector3(),b=new THREE.Vector3(),c=new THREE.Vector3();
  const n=assets.get(id); if(!n) return null; n.updateMatrixWorld(true);
  n.traverse(o=>{ if(o.isMesh && !o.userData.isOutline && o.material.map){ const p=o.geometry.attributes.position; a.fromBufferAttribute(p,0); if(!mat||p.count>area){ mat=o.material; area=p.count; } } });
  if(!mat) return null;
  const img=mat.map.image, W=img.width, H=img.height, cv=document.createElement('canvas'); cv.width=cv.height=256;
  cv.getContext('2d').drawImage(img,uv[0]*W,uv[1]*H,Math.max(1,(uv[2]-uv[0])*W),Math.max(1,(uv[3]-uv[1])*H),0,0,256,256);
  const t=new THREE.CanvasTexture(cv); t.encoding=mat.map.encoding; t.wrapS=t.wrapT=THREE.RepeatWrapping; t.repeat.set(1/size,1/size); t.anisotropy=4;
  texCache.set(id,t); return t;
}
const shade=(hex,f)=>{ const c=new THREE.Color(hex); c.multiplyScalar(f); return c; };
const lin=c=>c.clone().convertSRGBToLinear();
let plasterTex=null;
function plaster(){       // subtle hand-painted plaster grain so flat colours do not look plastic next to the original
  if(plasterTex) return plasterTex;
  const cv=document.createElement('canvas'); cv.width=cv.height=128; const x=cv.getContext('2d');
  x.fillStyle='#fff'; x.fillRect(0,0,128,128);
  for(let i=0;i<900;i++){ const v=238+Math.random()*17|0; x.fillStyle=`rgb(${v},${v},${v})`; x.fillRect(Math.random()*128,Math.random()*128,2+Math.random()*5,1+Math.random()*3); }
  plasterTex=new THREE.CanvasTexture(cv); plasterTex.encoding=THREE.sRGBEncoding; plasterTex.wrapS=plasterTex.wrapT=THREE.RepeatWrapping; plasterTex.repeat.set(0.02,0.02);
  return plasterTex;
}
function prismGeo(pts,y0,h,grow=0){
  const s=new THREE.Shape();
  pts.forEach(([x,z],i)=>{ const k=1+grow; i?s.lineTo(x*k,-z*k):s.moveTo(x*k,-z*k); });
  const g=new THREE.ExtrudeGeometry(s,{depth:h,bevelEnabled:false});
  g.rotateX(-Math.PI/2); g.translate(0,y0,0);
  // world-space UVs so the plaster grain has the same scale everywhere
  const p=g.attributes.position, n=g.attributes.normal, uv=g.attributes.uv;
  for(let i=0;i<p.count;i++){ const ax=Math.abs(n.getX(i)), ay=Math.abs(n.getY(i)); uv.setXY(i, ay>0.5?p.getX(i):(ax>0.5?p.getZ(i):p.getX(i)), ay>0.5?p.getZ(i):p.getY(i)); }
  return g;
}
function roofGeo(pts,kind,y0,w,d){
  if(kind==='gable' && pts.length===4){
    const hw=w/2*1.08, hd=d/2*1.08, h=Math.min(w,d)*0.38, along=w>=d, g=new THREE.BufferGeometry();
    const v=along?[[-hw,0,-hd],[hw,0,-hd],[hw,0,hd],[-hw,0,hd],[-hw,h,0],[hw,h,0]]:[[-hw,0,-hd],[hw,0,-hd],[hw,0,hd],[-hw,0,hd],[0,h,-hd],[0,h,hd]];
    const f=along?[[0,4,5],[0,5,1],[3,2,5],[3,5,4],[0,3,4],[1,5,2]]:[[0,1,4],[3,5,2],[0,4,5],[0,5,3],[1,2,5],[1,5,4]];
    g.setAttribute('position',new THREE.Float32BufferAttribute(f.flat().flatMap(i=>v[i]),3)); g.computeVertexNormals(); g.translate(0,y0,0);
    { const p=g.attributes.position, u=[]; for(let i=0;i<p.count;i++) u.push(p.getX(i)+p.getZ(i)*0.15, p.getZ(i)+p.getY(i)); g.setAttribute('uv',new THREE.Float32BufferAttribute(u,2)); }
    return g;
  }
  const h=Math.min(w,d)*0.42, k=1.08, apex=[0,h,0], g=new THREE.BufferGeometry(), pos=[];
  pts.forEach(([x,z],i)=>{ const [x2,z2]=pts[(i+1)%pts.length]; pos.push(x*k,0,z*k, ...apex, x2*k,0,z2*k); });
  g.setAttribute('position',new THREE.Float32BufferAttribute(pos,3)); g.computeVertexNormals(); g.translate(0,y0,0);
  { const p=g.attributes.position, u=[]; for(let i=0;i<p.count;i++) u.push(p.getX(i), p.getZ(i)+p.getY(i)); g.setAttribute('uv',new THREE.Float32BufferAttribute(u,2)); }
  return g;
}
const inkMat=new THREE.MeshBasicMaterial({color:0x14100e,side:THREE.BackSide});
function withOutline(group,mesh,thick=2.6){
  group.add(mesh);
  mesh.geometry.computeBoundingBox();
  const b=mesh.geometry.boundingBox, c=b.getCenter(new THREE.Vector3()), s=b.getSize(new THREE.Vector3());
  const o=new THREE.Mesh(mesh.geometry,inkMat); o.userData.isOutline=true;
  o.scale.set(1+2*thick/Math.max(s.x,1),1+2*thick/Math.max(s.y,1),1+2*thick/Math.max(s.z,1));
  o.position.copy(c).multiply(new THREE.Vector3(1,1,1).sub(o.scale));
  group.add(o);
}
function makeCustomHouse(c){
  const pts=Phase2Core.customFootprint(c.shape,c.w,c.d), d=c.shape==='square'?c.w:c.d, H=c.floors*FLOOR_H;
  const g=new THREE.Group(); g.name='CUSTOM_HOUSE';
  const wt=atlasTexture(WALL_TEX[c.wallTex]), rt=atlasTexture(ROOF_TEX[c.roofTex]);
  // textured walls/roofs keep a light tint of the chosen colour (white = original colours)
  const tint=(hex,t)=>t?lin(new THREE.Color(hex).lerp(new THREE.Color('#ffffff'),c.tintKeep===false?0:0.65)):lin(new THREE.Color(hex));
  const wall=new THREE.MeshLambertMaterial({color:tint(c.color,wt),map:wt||plaster()});
  // trims: darker shade of the wall colour; on original textures a warm wood brown like the diorama's ledges
  const trim=new THREE.MeshLambertMaterial({color:lin(wt?new THREE.Color('#7a5646').lerp(new THREE.Color(c.color),0.25):shade(c.color,0.62))});
  const roof=new THREE.MeshLambertMaterial({color:tint(c.roofColor,rt),map:rt||plaster(),side:THREE.DoubleSide});
  const mesh=(geo,mat)=>{ const m=new THREE.Mesh(geo,mat); m.userData.category='shell'; return m; };
  withOutline(g,mesh(prismGeo(pts,0,H),wall));
  withOutline(g,mesh(prismGeo(pts,0,10,0.035),trim),1.6);                       // plinth
  for(let f=1;f<c.floors;f++) withOutline(g,mesh(prismGeo(pts,f*FLOOR_H-3,5,0.045),trim),1.6);   // cornices
  withOutline(g,mesh(prismGeo(pts,H,6,0.07),c.roof==='flat'?roof:trim),1.6);     // roof slab / eaves
  if(c.roof==='flat') withOutline(g,mesh(prismGeo(pts,H+6,9,0.07),trim),1.6);   // parapet
  else withOutline(g,mesh(roofGeo(pts,c.roof,H+6,c.w,d),roof),2);
  g.userData={kind:'custom',custom:{...c}};
  return g;
}
const customLabel=c=>({rect:'obdélník',square:'čtverec',hexagon:'šestiúhelník',triangle:'trojúhelník',lshape:'tvar L'}[c.shape])+` ${c.floors} ${c.floors===1?'patro':c.floors<5?'patra':'pater'}`;
function renderCustomPanel(frag){
  const c=customParams, box=document.createElement('div'); box.style.gridColumn='1/-1'; box.style.display='grid'; box.style.gap='8px';
  const opt=(arr,v)=>arr.map(([k,l])=>`<button data-k="${k}" class="${k===v?'active':''}">${l}</button>`).join('');
  box.innerHTML=`<img id="customPreview" style="width:100%;aspect-ratio:1/1;border-radius:8px;background:#b9dcd6">
    <div class="muted">Tvar půdorysu</div><div class="row" id="cShape">${opt([['rect','▭ obdélník'],['square','□ čtverec'],['hexagon','⬡ šestiúhelník'],['triangle','△ trojúhelník'],['lshape','⌐ tvar L']],c.shape)}</div>
    <label>Šířka <b id="cwO">${c.w}</b><input id="cw" type="range" min="60" max="400" step="10" value="${c.w}" style="width:100%"></label>
    <label>Hloubka <b id="cdO">${c.d}</b><input id="cd" type="range" min="60" max="400" step="10" value="${c.d}" style="width:100%" ${c.shape==='square'?'disabled':''}></label>
    <label>Patra <b id="cfO">${c.floors}</b><input id="cf" type="range" min="1" max="8" step="1" value="${c.floors}" style="width:100%"></label>
    <div class="row" style="align-items:center"><label class="row" style="align-items:center">Barva zdí <input id="cc" type="color" value="${c.color}"></label><label class="row" style="align-items:center">Střecha <input id="crc" type="color" value="${c.roofColor}"></label></div>
    <div class="muted">Povrch zdí (z originálu)</div><div class="row" id="cWallTex">${opt(Object.entries(WALL_TEX).map(([k,v])=>[k,v[0]]),c.wallTex||'color')}</div>
    <div class="muted">Povrch střechy</div><div class="row" id="cRoofTex">${opt(Object.entries(ROOF_TEX).map(([k,v])=>[k,v[0]]),c.roofTex||'color')}</div>
    <div class="muted">Střecha</div><div class="row" id="cRoof">${opt([['flat','rovná'],['pyramid','jehlan'],['gable','sedlová']],c.roof)}</div>
    <button id="cPlace" class="primary">🏠 Položit tento dům</button>
    <button id="cApply" ${selected?.userData.kind==='custom'?'':'disabled'}>Změnit vybraný vlastní dům</button>
    <div class="muted">Pak vlevo DÍLY → okna, dveře, klimatizace… namiř na zeď svého domu.</div>`;
  frag.appendChild(box);
  const update=()=>{ try{ localStorage.setItem('tokyoBuilder.custom',JSON.stringify(customParams)); }catch{}
    $('customPreview').src=thumbnail(makeCustomHouse(customParams)); };
  requestAnimationFrame(()=>{
    update();
    box.querySelectorAll('#cShape button').forEach(b=>b.onclick=()=>{ customParams.shape=b.dataset.k; renderPalette(); });
    box.querySelectorAll('#cRoof button').forEach(b=>b.onclick=()=>{ customParams.roof=b.dataset.k; renderPalette(); });
    box.querySelectorAll('#cWallTex button').forEach(b=>b.onclick=()=>{ customParams.wallTex=b.dataset.k; renderPalette(); });
    box.querySelectorAll('#cRoofTex button').forEach(b=>b.onclick=()=>{ customParams.roofTex=b.dataset.k; renderPalette(); });
    for(const [id,k] of [['cw','w'],['cd','d'],['cf','floors']]){ const el=$(id); el.oninput=()=>{ customParams[k]=+el.value; $(id+'O').textContent=el.value; }; el.onchange=update; }
    $('cc').oninput=()=>{ customParams.color=$('cc').value; }; $('cc').onchange=update;
    $('crc').oninput=()=>{ customParams.roofColor=$('crc').value; }; $('crc').onchange=update;
    $('cPlace').onclick=()=>startTool({kind:'custom',params:{...customParams}});
    $('cApply').onclick=applyCustomToSelected;
  });
}
// Rebuild the selected player house with the panel settings; parts placed on it stay on it. Undoable.
function applyCustomToSelected(){
  if(selected?.userData.kind!=='custom') return hud('Nejdřív klikni na svůj vlastní dům ve scéně.');
  const old=selected, parent=old.parent, nu=makeCustomHouse({...customParams});
  nu.position.copy(old.position); nu.rotation.copy(old.rotation);
  for(const k of old.children.filter(c=>c.userData.kind)) nu.add(k);
  parent.remove(old); parent.add(nu);
  pushUndo({type:'replace',old,nu,parent}); select(nu); changed(); hud('Dům změněn. (Ctrl+Z vrátí původní.)');
}

const isHouse=o=>o?.userData.kind==='house'||o?.userData.kind==='custom';
// tool spec that recreates a placed item (move / copy)
function toolFor(obj){ const spec=toolSpec(obj); spec.mirror=obj.scale.x<0; return spec; }
function toolSpec(obj){ const u=obj.userData; return u.kind==='house'?{kind:'house',id:u.house,mode:u.mode,tint:u.tint,expanded:u.expanded,rotation:obj.rotation.y}:u.kind==='custom'?{kind:'custom',params:{...u.custom},rotation:obj.rotation.y}:{kind:'asset',id:u.asset,rotation:assets.get(u.asset).userData.facing?0:obj.rotation.y}; }

// ---------- thumbnails ----------
let thumbRenderer=null;
function thumbnail(object,size=128,dir=null){
  if(!thumbRenderer){ thumbRenderer=new THREE.WebGLRenderer({antialias:true,preserveDrawingBuffer:true,alpha:false}); thumbRenderer.setSize(size,size); thumbRenderer.outputEncoding=THREE.sRGBEncoding; }
  const s=new THREE.Scene(); s.background=new THREE.Color(0xb9dcd6);
  s.add(new THREE.HemisphereLight(0xffffff,0x6b7280,1.2)); const d=new THREE.DirectionalLight(0xffffff,1.1); d.position.set(4,8,5); s.add(d);
  const o=object.clone(); s.add(o); o.updateMatrixWorld(true);
  const box=new THREE.Box3().setFromObject(o), c=box.getCenter(new THREE.Vector3()), span=Math.max(...box.getSize(new THREE.Vector3()).toArray(),.5);
  const cam=new THREE.PerspectiveCamera(35,1,span/100,span*20); cam.position.copy(c).add(dir?new THREE.Vector3(dir[0],0.45,dir[1]).normalize().multiplyScalar(span*1.9):new THREE.Vector3(span*1.0,span*.7,span*1.6)); cam.lookAt(c);
  thumbRenderer.render(s,cam);
  return thumbRenderer.domElement.toDataURL('image/png');
}
function thumbFor(key,make,dir){ if(!thumbCache.has(key)) thumbCache.set(key,thumbnail(make(),128,dir)); return thumbCache.get(key); }

// ---------- palette ----------
let paletteTab='houses';
function renderPalette(){
  const el=$('palette'), frag=document.createDocumentFragment();
  $('tabHouses').classList.toggle('active',paletteTab==='houses'); $('tabParts').classList.toggle('active',paletteTab==='parts'); $('tabStreet').classList.toggle('active',paletteTab==='street'); $('tabCustom').classList.toggle('active',paletteTab==='custom');
  $('partFilters').hidden=paletteTab!=='parts';
  if(paletteTab==='custom') renderCustomPanel(frag);
  else if(paletteTab==='street'){
    const box=document.createElement('div'); box.style.gridColumn='1/-1'; box.style.display='grid'; box.style.gap='6px';
    box.innerHTML=`<div class="muted">Kresli tahem (myší nebo prstem) po zemi. Koleje se kreslí rovně a navazují na původní koleje; zatáčka je ta originální a potřebuje aspoň 2 pole rovně před i za sebou. Silnice a chodník mají texturu z originálu.</div>`;
    for(const [id,label] of [['track','Koleje (kusy z originálu)'],['road','Silnice'],['sidewalk','Chodník'],['erase','Guma (maže i koleje)']]){
      const b=document.createElement('button'); b.textContent=label; if(tool?.kind==='tile'&&tool.id===id) b.classList.add('active');
      b.onclick=()=>startTool({kind:'tile',id}); box.appendChild(b);
    }
    { const b=document.createElement('button'); b.textContent=catenary?'⚡ Původní sloupy a dráty podél kolejí: ZAPNUTO':'⚡ Původní sloupy a dráty podél kolejí: vypnuto'; if(catenary) b.classList.add('active'); b.onclick=()=>{ catenary=!catenary; refreshAllTracks(); changed(); renderPalette(); }; box.appendChild(b); }
    if(tramAssetId()){ const b=document.createElement('button'); b.className='primary'; b.textContent='🚋 Položit tramvaj na koleje'; if(tool?.kind==='tram') b.classList.add('active'); b.onclick=()=>startTool({kind:'tram',id:tramAssetId()}); box.appendChild(b); }
    const tip=document.createElement('div'); tip.className='muted'; tip.textContent='Nakresli koleje, polož na ně tramvaj a stiskni ▶ PLAY nahoře.'; box.appendChild(tip);
    // context: what fits next to what you are drawing
    const ctxGroups=tool?.id==='track'?[['poles','Ke kolejím: sloupy a dráty']]:tool?.id==='road'||tool?.id==='sidewalk'?[['street','K silnici: poklopy, skvrny, schody'],['big','K silnici: automaty a velké věci']]:[['poles','Ke kolejím: sloupy a dráty'],['street','K silnici: poklopy, skvrny, schody']];
    for(const [g,title] of ctxGroups){
      const h=document.createElement('div'); h.className='muted'; h.style.marginTop='6px'; h.innerHTML=`<b>${title}</b>`; box.appendChild(h);
      const grid=document.createElement('div'); grid.style.display='grid'; grid.style.gridTemplateColumns='repeat(3,minmax(0,1fr))'; grid.style.gap='6px';
      for(const d of designs.filter(x=>x.group===g).slice(0,9)){
        const card=document.createElement('div'); card.className='card'; card.innerHTML=`<img alt=""><span>${d.ids.length>1?'×'+d.ids.length:'1×'}</span>`;
        card.onclick=()=>startTool({kind:'asset',id:d.rep.name}); grid.appendChild(card); lazyThumb(card.querySelector('img'),'asset:'+d.rep.name,()=>makeAsset(d.rep.name));
      }
      const more=document.createElement('button'); more.textContent='Všechny ›'; more.onclick=()=>{ paletteTab='parts'; $('catFilter').value=g; renderPalette(); };
      box.appendChild(grid); box.appendChild(more);
    }
    frag.appendChild(box);
  } else if(paletteTab==='houses'){
    for(const h of houses.values()){
      const row=document.createElement('div'); row.className='house';
      row.innerHTML=`<img alt=""><div><b>${houseName(h.name)}</b>${h.incomplete?' <span class="warn">· useknutý</span>':''}<div class="muted">${HOUSE_CZ[h.name]?.[1]||''}</div><div class="muted">${h.shell.length} stavebních + ${h.details.length} dílů</div>${ORIGINAL_MODE?'<div class="btns"><button data-m="bare">Postavit stavbu</button></div>':''}<div class="btns" ${ORIGINAL_MODE?'hidden':''}><button data-m="raw" title="jen zdi">Úplně holý</button><button data-m="turnkey" title="stavba + okna, dveře, výlohy, zábradlí, markýzy">Na klíč</button><button data-m="full" title="se vším: cedule, světla, klimatizace, kytky…">Celý</button></div></div>`;
      const all=[...houses.keys()].map(housePivot), mid=all.reduce((a,p)=>a.add(p),new THREE.Vector3()).multiplyScalar(1/all.length), out=housePivot(h.name).sub(mid);
      // the side with the house's famous sign (checked on renders); otherwise the street side
      const FRONT={PINK_TOWER:[0.25,1],ROOF_TOWER:[0.25,1],CORRUGATED:[1,0.25]};
      const dir=FRONT[h.name]||(out.lengthSq()>1?[out.x,out.z]:null);
      row.querySelector('img').src=thumbFor('house3:'+h.name,()=>{ const g=makeHouse(h.name,'full'); return g; },dir);
      row.querySelectorAll('button').forEach(b=>{ b.onclick=()=>startTool({kind:'house',id:h.name,mode:b.dataset.m}); if(tool?.kind==='house'&&tool.id===h.name&&tool.mode===b.dataset.m) b.classList.add('active'); });
      frag.appendChild(row);
    }
  } else {
    const cat=$('catFilter').value, house=$('houseFilter').value, q=$('partSearch').value.trim().toLowerCase();
    const label=g=>PART_GROUPS.find(x=>x[0]===g)?.[1]||g;
    const qf=fold(q), wordGroups=Object.entries(SEARCH_WORDS).filter(([w])=>w.startsWith(qf)||qf.startsWith(w)).flatMap(([,g])=>g);
    const text=d=>fold((d.name||'')+' '+label(d.group)+' '+(d.rep.userData.combo||'')+' '+(d.rep.userData.kit||'')+' '+[...d.houses].map(houseName).join(' ')+' '+(CATEGORY_CZ[d.rep.userData.category]||'')+' '+d.ids.join(' '));
    // a typed word finds parts by their NAME first (stem: "sakura" finds "sakury"); only if no name fits, whole groups
    const stem=qf.length>4?qf.slice(0,-1):qf, byName=d=>fold((d.name||'')+' '+[...d.houses].map(houseName).join(' ')).includes(stem);
    const anyName=q&&designs.some(byName);
    const list=designs.filter(d=>(q||cat==='all'||d.group===cat)&&(cat==='misc'||q||d.group!=='misc')&&(house==='all'||d.houses.has(house))&&(!q||(anyName?byName(d):wordGroups.includes(d.group))));
    for(const d of list){
      const n=d.rep;
      const card=document.createElement('div'); card.className='card'+(tool?.kind==='asset'&&d.ids.includes(tool.id)?' active':'');
      const k='D'+designs.indexOf(d), tot=(targetsByKey.get(k)||[]).length, rem=tot-(doneKeys.get(k)||0);
      card.innerHTML=`<img alt="" loading="lazy"><span title="${d.ids.join(', ')}">${ORIGINAL_MODE&&tot?(rem?`<b>zbývá ${rem}</b> `:'✓ '):''}${d.name||label(d.group).split(' ')[0]}${d.ids.length>1?` <b>×${d.ids.length}</b>`:''}</span>`;
      card.onclick=()=>startTool({kind:'asset',id:n.name});
      frag.appendChild(card);
      lazyThumb(card.querySelector('img'),'asset:'+n.name,()=>makeAsset(n.name));
    }
    if(!list.length){ const p=document.createElement('div'); p.className='muted'; p.style.gridColumn='1/-1'; p.textContent='Žádné díly pro tento filtr.'; frag.appendChild(p); }
  }
  el.replaceChildren(frag);
}
const thumbObserver=new IntersectionObserver(entries=>{
  for(const e of entries) if(e.isIntersecting){ const img=e.target; thumbObserver.unobserve(img); img.src=thumbFor(img.dataset.key,img._make); }
},{root:null,rootMargin:'200px'});
function lazyThumb(img,key,make){ if(thumbCache.has(key)){ img.src=thumbCache.get(key); return; } img.dataset.key=key; img._make=make; thumbObserver.observe(img); }
// ---------- part groups (finer than the 16 types) + duplicates ----------
// Many parts are exact copies (23 identical bottles, 12 identical pots…): the palette shows each design once with ×N.
const PART_GROUPS=[
  ['windows','Okna, dveře, výlohy'],['signs_big','Velké reklamy a billboardy'],['signs','Cedule a nápisy'],['lights','Světla a lampiony'],
  ['ac','Klimatizace a technika'],['awnings','Markýzy a stříšky'],['roof','Na střechu (antény, nástavby)'],['poles','Sloupy, dráty a kabely'],
  ['pipes','Trubky a okapy'],['railing','Zábradlí a ploty'],['trees','Stromy a keře'],['plants','Kytky a rostlinky'],
  ['food','Jídlo a drobnosti'],['boxes','Krabice, bedny, nádoby'],['kit','Sada silnice z originálu: chodník, obrubník, roh'],['pots','Květináče a truhlíky'],['grime','Špína a praskliny na zdi'],['misc','Ostatní (pomocné kusy)'],['big','Velké předměty (tramvaj, automaty…)'],['street','Ulice: poklopy, skvrny, schody'],
];
function groupOf(n){
  const u=n.userData, c=u.category, s=u.size||[1,1,1], diag=Math.hypot(...s), maxE=Math.max(...s);
  let wire=false; n.traverse(o=>{ if(o.isMesh && /wire|Object532|Object531|Material_#5516/.test(o.name)) wire=true; });
  if(['window','door','shopfront'].includes(c)) return 'windows';
  if(c==='sign') return diag>60?'signs_big':'signs';
  if(c==='light') return 'lights';
  if(c==='ac') return 'ac';
  if(c==='awning') return 'awnings';
  if(c==='roofprop') return 'roof';
  if(c==='pipe') return (wire||maxE>140||(s[1]>90&&s[0]<15&&s[2]<15))?'poles':'pipes';
  if(c==='railing') return 'railing';
  if(c==='plant') return diag>30?'trees':'plants';
  if(c==='whole_object') return diag<14?'food':diag<45?'boxes':'big';
  if(u.kit) return 'kit';
  if(['road','decal','stairs'].includes(c)) return 'street';
  return null;                                       // house structure → DOMY / VLASTNÍ, not a loose part
}
// search words → groups (parts have no names of their own, so everyday words lead to the right group)
const SEARCH_WORDS={kuzel:['boxes'],kuzely:['boxes'],kanal:['street','kit'],kanaly:['street','kit'],vpust:['street'],poklop:['street'],patnik:['railing','street'],obrubnik:['kit'],roh:['kit'],prechod:['street'],cara:['street'],silnice:['kit','street'],chodnik:['kit'],
  lampa:['lights'],svetlo:['lights'],lampion:['lights'],strom:['trees'],ker:['trees'],kytka:['plants'],kvetina:['plants'],rostlina:['plants','trees'],
  cedule:['signs','signs_big'],napis:['signs'],reklama:['signs_big'],billboard:['signs_big'],klimatizace:['ac'],okno:['windows'],dvere:['windows'],vyloha:['windows'],
  sloup:['poles'],drat:['poles'],kabel:['poles'],trubka:['pipes'],okap:['pipes'],krabice:['boxes'],bedna:['boxes'],kos:['boxes'],jidlo:['food'],lahev:['food'],
  automat:['big'],tramvaj:['big'],kolo:['big'],bicykl:['big'],plot:['railing'],zabradli:['railing'],markyza:['awnings'],strecha:['roof'],antena:['roof']};
const fold=t=>t.normalize('NFD').replace(/[̀-ͯ]/g,'').toLowerCase();
let designs=null;     // [{rep:node, ids:[...], group}]
// ---------- composite objects ----------
// Some real objects are scattered over many catalog pieces (a bicycle = tyres, rims, frame, seat, bars, pedals…).
// They are rebuilt as ONE synthetic catalog asset COMBO_* (members at their original offsets), which the palette,
// placing, moving, saving and "Původní Tokio" treat like any other part. Members are then hidden from the palette.
const comboMembers=new Set();
function boxOfAsset(n){ const o=n.userData.origin, s=n.userData.size; return {min:[o[0]-s[0]/2,o[1],o[2]-s[2]/2],max:[o[0]+s[0]/2,o[1]+s[1],o[2]+s[2]/2]}; }
function touchingClusters(cands,maxGap){
  const bx=cands.map(boxOfAsset), par=cands.map((_,i)=>i), f=x=>par[x]===x?x:(par[x]=f(par[x]));
  const gap=(a,b)=>{ let g=0; for(let k=0;k<3;k++) g=Math.max(g,a.min[k]-b.max[k],b.min[k]-a.max[k]); return g; };
  for(let i=0;i<cands.length;i++) for(let j=i+1;j<cands.length;j++) if(gap(bx[i],bx[j])<maxGap) par[f(i)]=f(j);
  const g={}; cands.forEach((n,i)=>(g[f(i)]=g[f(i)]||[]).push(n)); return Object.values(g);
}
function addCombo(id,label,members){
  const box={min:[Infinity,Infinity,Infinity],max:[-Infinity,-Infinity,-Infinity]};
  for(const n of members){ const b=boxOfAsset(n); for(let k=0;k<3;k++){ box.min[k]=Math.min(box.min[k],b.min[k]); box.max[k]=Math.max(box.max[k],b.max[k]); } }
  const pivot=[(box.min[0]+box.max[0])/2,box.min[1],(box.min[2]+box.max[2])/2], node=new THREE.Group(); node.name=id;
  for(const n of members){ const c=n.clone(); c.position.set(...n.userData.origin).sub(new THREE.Vector3(...pivot)); node.add(c); comboMembers.add(n.name); }
  node.userData={id,category:'whole_object',attach:'ground',house:'STREET',origin:pivot,size:[0,1,2].map(k=>box.max[k]-box.min[k]),combo:label,members:members.map(n=>n.name)};
  assets.set(id,node);
}
function buildCombos(){
  // bicycles at the yellow bike stand: small loose pieces that touch each other, around the stand
  const stand=[...assets.values()].find(n=>n.userData.category==='railing'&&n.name==='ASSET_268');
  if(!stand) return;
  const o=stand.userData.origin;
  const cands=[...assets.values()].filter(n=>{ const p=n.userData.origin, s=n.userData.size||[99,99,99];
    return ['whole_object','pipe','roofprop','light','ac'].includes(n.userData.category) && n.userData.house==='STREET' && Math.max(...s)<40
      && Math.abs(p[0]-o[0])<30 && p[1]<o[1]+50 && p[1]>o[1]-5 && Math.abs(p[2]-o[2])<85 && Math.max(...s)>0; });
  touchingClusters(cands,1.2).filter(g=>g.length>=12).forEach((g,i)=>addCombo(`COMBO_BIKE_${i+1}`,'Kolo (jízdní)',g));
}
// ---------- road kit (Phase 2U: cut out of the ORIGINAL street) ----------
// The original street (asphalt, sidewalks, curbs, rounded corners) is ONE big slab (ASSET_028). Road and sidewalk
// tiles and the curb pieces are 40×40 squares CUT OUT of that slab (its own geometry, UVs, texture and outline) at
// places measured on it: curbs on the edge of the tile so pieces line up. Road markings, crosswalk stripes and drains
// are the original decals/parts (Ulice → díly). Each piece snaps to the 40 street grid; R turns it by 90°.
const SLAB_CUTS={
  road:     {x:[-200,-160], z:[205,245]},          // plain asphalt of the bottom street (y 0)
  sidewalk: {x:[-258,-218], z:[40,80]},            // plain paving of the left block (y 3.3)
  curb:     {x:[20,60],     z:[-195.4,-155.4]},    // paving + curb, the curb's foot on the -z edge (road beyond it)
  corner:   {x:[84,124],    z:[-195.4,-155.4]},    // the rounded corner of the same block: curbs on the -z and +x edges
};
const slabCutCache=new Map();
function slabCut(name){
  if(slabCutCache.has(name)) return slabCutCache.get(name);
  const {x:[xa,xb],z:[za,zb]}=SLAB_CUTS[name], cx=(xa+xb)/2, cz=(za+zb)/2;
  const p=slabPiece(()=>true, [[-1,0,-xa],[1,0,xb],[0,-1,-za],[0,1,zb]], (x,z)=>[x-cx,z-cz]);
  slabCutCache.set(name,p); return p;
}
const REMOVED_KIT=new Set(['KIT_CURB','KIT_CORNER_IN','KIT_CROSSWALK','KIT_LINE_DASH','KIT_LINE','KIT_STOPLINE','KIT_BIKE_LANE','KIT_DRAIN']);   // own shapes before Phase 2U
function addKitPiece(id,label,cut){
  const node=slabCut(cut).clone(); node.name=id;
  if(cut==='curb'||cut==='corner'){ const under=slabCut('road').clone(); under.position.y=-0.05; node.add(under); }   // asphalt under the cut (no gap at the curb's foot)
  node.traverse(o=>{ if(o.isMesh) o.name=id; });
  const b=new THREE.Box3().setFromObject(node), sz=b.getSize(new THREE.Vector3());
  node.userData={id,category:'road',attach:'ground',house:'STREET',origin:[0,0,0],size:sz.toArray(),kit:label};
  assets.set(id,node);
}
function buildRoadKit(){
  if(!assets.has('ASSET_028')) return;
  addKitPiece('KIT_SIDEWALK_CURB','Chodník s obrubníkem (z originálu)','curb');
  addKitPiece('KIT_CORNER','Zaoblený roh chodníku (z originálu)','corner');
  addKitPiece('KIT_ROAD','Kus silnice (z originálu)','road');
  addKitPiece('KIT_SIDEWALK','Kus chodníku (z originálu)','sidewalk');
}
function buildDesigns(){
  const sig=n=>{ const parts=[]; n.traverse(o=>{ if(o.isMesh&&!o.userData.isOutline) parts.push(o.material.name+':'+o.geometry.attributes.position.count); }); parts.sort();
    return n.userData.category+'|'+parts.join(',')+'|'+n.userData.size.map(v=>Math.round(v)).sort((a,b)=>a-b).join('x'); };
  const m=new Map();
  for(const n of assets.values()){ if(comboMembers.has(n.name)) continue; const g=groupOf(n); if(!g) continue; const k=sig(n); if(!m.has(k)) m.set(k,{rep:n,ids:[],group:g,houses:new Set()}); const d=m.get(k); d.ids.push(n.name); d.houses.add(n.userData.house); }
  designs=[...m.values()];
  for(const d of designs){                           // reviewed name + corrected group
    const hit=d.ids.map(id=>partNames[id]).find(Boolean);
    if(hit){ d.name=hit[0]; if(hit[1]) d.group=hit[1]; }
    d.name=d.name||d.rep.userData.combo||d.rep.userData.kit||null;
  }
}
function initFilters(){
  buildCombos(); buildRoadKit(); buildDesigns();
  const count=g=>designs.filter(d=>d.group===g).length;
  $('catFilter').innerHTML=`<option value="all">Vše (${designs.length} různých dílů)</option>`+PART_GROUPS.filter(([g])=>count(g)).map(([g,l])=>`<option value="${g}">${l} (${count(g)})</option>`).join('');
  $('catFilter').value='signs';
  $('houseFilter').innerHTML=`<option value="all">Ze všech domů</option>`+[...houses.keys(),'STREET'].map(h=>`<option value="${h}">${h==='STREET'?'z ulice':'z: '+houseName(h)}</option>`).join('');
  $('catFilter').onchange=$('houseFilter').onchange=renderPalette;
  $('partSearch').oninput=renderPalette;
}
function _oldInitFilters(){
  const cats=[...new Set([...assets.values()].map(n=>n.userData.category))].sort((a,b)=>(CATEGORY_CZ[a]||a).localeCompare(CATEGORY_CZ[b]||b,'cs'));
  $('catFilter').innerHTML=`<option value="all">Všechny typy (${assets.size})</option>`+cats.map(c=>`<option value="${c}">${CATEGORY_CZ[c]||c} (${[...assets.values()].filter(n=>n.userData.category===c).length})</option>`).join('');
  $('catFilter').value=cats.includes('sign')?'sign':'all';
  $('houseFilter').innerHTML=`<option value="all">Ze všech domů</option>`+[...houses.keys(),'STREET'].map(h=>`<option value="${h}">${h==='STREET'?'z ulice':'z '+h}</option>`).join('');
  $('catFilter').onchange=$('houseFilter').onchange=renderPalette;
}

// ---------- scene ----------
function init3D(){
  scene=new THREE.Scene(); scene.background=new THREE.Color(0xb9dcd6);
  camera=new THREE.PerspectiveCamera(40,1,1,90000); camera.position.set(700,600,900);
  renderer=new THREE.WebGLRenderer({antialias:true,logarithmicDepthBuffer:true}); /* precise depth: no flicker between close surfaces */ renderer.domElement.style.touchAction='none'; /* touch drags go to the builder, not page scrolling */ renderer.setPixelRatio(Math.min(devicePixelRatio,2)); renderer.outputEncoding=THREE.sRGBEncoding;
  $('viewport').prepend(renderer.domElement);
  controls=new THREE.OrbitControls(camera,renderer.domElement); controls.enableDamping=true; controls.dampingFactor=.08; controls.target.set(0,100,0);
  scene.add(new THREE.HemisphereLight(0xffffff,0x6b7280,1.2)); const d=new THREE.DirectionalLight(0xffffff,1.1); d.position.set(4,8,5); scene.add(d);
  ground=new THREE.Mesh(new THREE.PlaneGeometry(6000,6000),new THREE.MeshLambertMaterial({color:new THREE.Color(0x9fb8b2).convertSRGBToLinear()})); ground.rotation.x=-Math.PI/2; ground.position.y=-0.8; /* just under street level (roads of the original lie at y=0) */ ground.name='GROUND'; scene.add(ground);
  const grid=new THREE.GridHelper(6000,120,0x7f9a94,0x8ea9a3); grid.position.y=-0.75; scene.add(grid);
  placedRoot=new THREE.Group(); placedRoot.name='PLACED'; scene.add(placedRoot);
  tilesRoot=new THREE.Group(); tilesRoot.name='TILES'; scene.add(tilesRoot); polesRoot=new THREE.Group(); polesRoot.name='TRACK_POLES'; scene.add(polesRoot);
  tileGhost=new THREE.Mesh(new THREE.BoxGeometry(TILE,1,TILE),new THREE.MeshBasicMaterial({color:0xffffff,transparent:true,opacity:.35,depthWrite:false})); tileGhost.visible=false; scene.add(tileGhost);
  const resize=()=>{ const w=$('viewport').clientWidth,h=$('viewport').clientHeight; camera.aspect=w/h; camera.updateProjectionMatrix(); renderer.setSize(w,h,false); };
  new ResizeObserver(resize).observe($('viewport')); resize();
  let last=performance.now();
  // real elapsed time (capped at 0.25 s so returning to a background tab does not teleport the tram)
  (function loop(t){ const dt=Math.min(((t||last)-last)/1000,1); last=t||last; if(playing) tick(dt); controls.update(); updateActionBar(); if(selectionBox) selectionBox.update(); renderer.render(scene,camera); requestAnimationFrame(loop); })();
}

// ---------- picking & placement ----------
const ray=new THREE.Raycaster(), mouse=new THREE.Vector2();
function pointer(e){ const r=renderer.domElement.getBoundingClientRect(); mouse.set(((e.clientX-r.left)/r.width)*2-1,-((e.clientY-r.top)/r.height)*2+1); ray.setFromCamera(mouse,camera); }
// Placed items nest: a sign put on a house becomes the house's child and moves/rotates/deletes with it.
function itemAt(o){ while(o && o!==placedRoot && !o.userData.kind) o=o.parent; return o===placedRoot?null:o; }
function isInside(o,ancestor){ while(o){ if(o===ancestor) return true; o=o.parent; } return false; }
// First surface under the cursor (placed objects or ground), ignoring outline hulls and the object being moved
// (three.js raycasting does not skip invisible objects).
function surfaceHit(exclude){
  const targets=[]; placedRoot.traverse(o=>{ if(o.isMesh && !o.userData.isOutline && !(exclude && isInside(o,exclude))) targets.push(o); }); targets.push(ground);
  const hit=ray.intersectObjects(targets,false)[0]; if(!hit) return null;
  const n=hit.face?hit.face.normal.clone().transformDirection(hit.object.matrixWorld):new THREE.Vector3(0,1,0);
  if(hit.object===ground){ n.set(0,1,0); hit.point.y=0; }    // the visible ground sits a hair lower; building level stays 0
  if(n.dot(ray.ray.direction)>0) n.negate();       // double-sided walls: face the camera
  return {point:hit.point, normal:n, item:hit.object===ground?null:itemAt(hit.object)};
}
// The tram snaps onto the nearest track cell, lined up with the track; never two trams in one cell.
function placeTramGhost(){
  const g=tool.ghost, p=groundPoint(); if(!p){ g.visible=false; return; }
  const cell=nearestTrackCell(p.x,p.z,1.5), fo=tramForward();
  tool.blocked=false; tool.onTrack=!!cell;
  if(cell){
    const set=trackSet(), nb=trackNeighbours(set,cell), P=trackPath(cell,null,nb[0]||null,set), m=nb[0]?P.at(0):P.at(P.length);   // middle of the cell's piece
    g.position.set(m.x,0,m.z); g.rotation.set(0,m.heading+fo+tool.rotation,0);
    tool.blocked=placedRoot.children.some(o=>o.userData.kind==='asset'&&tramOf(o)&&Math.hypot(o.position.x-g.position.x,o.position.z-g.position.z)<TG.sx*0.9);
    hud(tool.blocked?'Tady už tramvaj stojí — vyber jiné místo na kolejích.':'Tramvaj na koleji · klik = položit · R = otočit směr jízdy · Esc = zrušit');
  } else {
    g.position.set(p.x,0,p.z); g.rotation.set(0,tool.rotation,0);
    hud(tracks.size?'Najeď myší blíž ke kolejím — tramvaj se na ně sama přichytí.':'Nejdřív nakresli koleje (ULICE → Koleje), pak polož tramvaj.');
  }
  g.visible=true;
}
function placeGhost(){
  if(!tool) return;
  if(tool.kind==='tram') return placeTramGhost();
  const hit=surfaceHit(tool.moving?.obj); if(!hit){ tool.ghost.visible=false; return; }
  let {point,normal,item}=hit;
  // Ground-standing things (houses, crates, plants) never stick sideways onto walls: drop them onto what is below.
  const groundOnly=tool.kind==='house' || tool.kind==='custom' || tool.attach==='ground';
  // houses always stand on the ground (never on another roof); other ground things may stand on flat surfaces
  // the gable tower is a rooftop extension in the original (it stands on Dům 1887): it may sit on a flat roof
  const roofOk=tool.kind==='house'&&tool.id==='GABLE_TOWER'&&normal.y>0.9;
  if((tool.kind==='house'||tool.kind==='custom')&&!roofOk){ const gp=groundPoint(); if(gp){ point=gp; normal=new THREE.Vector3(0,1,0); item=null; } }
  else if(groundOnly && normal.y<0.7){ const plane=new THREE.Plane(new THREE.Vector3(0,1,0),0); point=ray.ray.intersectPlane(plane,new THREE.Vector3())||point; normal=new THREE.Vector3(0,1,0); item=null; }
  tool.hostItem=tool.kind==='asset'?item:null;     // houses always stand on the ground
  // wall / roof parts must sit ON a house (or another part) — never on the bare ground or in the air
  tool.needsHost=tool.kind==='asset' && (tool.attach==='wall'||tool.attach==='roof') && !item;
  tool.ghost.traverse(o=>{ if(o.isMesh&&!o.userData.isOutline) o.material.opacity=tool.needsHost?0.3:0.8; });
  if(tool.needsHost) hud('Tenhle díl patří NA DŮM — najeď myší / prstem na zeď nebo střechu, sám se přilepí.');
  // Wall details turn their front (remembered from the original house) towards the wall normal; R/Q/E add an offset.
  const facing=tool.kind==='asset' && assets.get(tool.id).userData.facing;
  tool.autoRotation=(facing && Math.abs(normal.y)<0.5)?rotationToFace(facing,[normal.x,normal.y,normal.z]):0;
  const g=tool.ghost; g.visible=true; g.position.set(0,0,0); g.rotation.set(0,tool.autoRotation+tool.rotation,0); g.scale.set(tool.mirror?-1:1,1,1); g.updateMatrixWorld(true);
  const box=new THREE.Box3().setFromObject(g), c=box.getCenter(new THREE.Vector3()), h=box.getSize(new THREE.Vector3()).multiplyScalar(.5);
  const p=surfacePlacement(c.toArray(),h.toArray(),point.toArray(),normal.toArray());
  if(tool.kind==='asset' && assets.get(tool.id)?.userData.kit && normal.y>0.99){ [p[0],p[2]]=tileCenter(...tileAt(point.x,point.z)); p[1]=point.y; }   // road kit = street tiles
  if((tool.kind==='house'||tool.kind==='custom') && $('gridSnap').checked && normal.y>0.99 && Math.abs(point.y)<1e-3){ p[0]=snapToGrid(p[0],GROUND_GRID); p[2]=snapToGrid(p[2],GROUND_GRID); }
  g.position.set(...p);
  tool.snapNote='';
  if(ORIGINAL_MODE){ snapGhostToTarget(); if(tool.snapTarget) return; }
  if(tool.kind==='house'||tool.kind==='custom'){
    // Click onto neighbouring houses: walls touch, fronts line up (wins over the grid).
    g.updateMatrixWorld(true);
    const others=placedRoot.children.filter(o=>isHouse(o) && o!==tool.moving?.obj).map(o=>({...footprintOf(o),name:o.userData.house||'tvému domu'}));
    const strict=$('strictHouses')?.checked;
    const fp=footprintOf(g), overlapping=others.some(o=>Math.min(fp.maxX,o.maxX)-Math.max(fp.minX,o.minX)>1&&Math.min(fp.maxZ,o.maxZ)-Math.max(fp.minZ,o.minZ)>1);
    // free mode (default): houses may sit into each other like in the original block; magnet only when apart
    const snap=(!strict&&overlapping)?{dx:0,dz:0}:snapFootprint(fp,others,HOUSE_SNAP);
    tool.blocked=strict&&!!snap.blocked;
    if(snap.snapX||snap.snapZ){ g.position.x+=snap.dx; g.position.z+=snap.dz; tool.snapNote=`přicvaknuto k ${houseName((snap.snapX||snap.snapZ).to.name)}`; }
    if(tool.blocked) tool.snapNote='sem se nevejde — posuň myš jinam';
    hud(`Pokládáš dům ${tool.kind==='custom'?'(vlastní)':houseName(tool.id)+' ('+MODE_CZ[tool.mode]+')'}${tool.snapNote?' · '+tool.snapNote:''} · klik = položit · R = otočit · Esc = konec`);
  }
}
// Ground footprint of a house = where its WALLS are: 5–95 % range of points spread evenly over the structure surface,
// so stilts, decks, awnings and beams sticking out do not keep neighbours away (they may overlap, like in the original).
const coreCache=new Map();
function houseCore(name){
  if(coreCache.has(name)) return coreCache.get(name);
  const g=makeHouse(name,'bare'); g.updateMatrixWorld(true);
  const xs=[], zs=[], a=new THREE.Vector3(), b=new THREE.Vector3(), c=new THREE.Vector3();
  g.traverse(o=>{
    if(!o.isMesh || o.userData.isOutline) return;
    const pos=o.geometry.attributes.position, idx=o.geometry.index, n=idx?idx.count:pos.count;
    for(let t=0;t<n;t+=3){
      a.fromBufferAttribute(pos,idx?idx.getX(t):t).applyMatrix4(o.matrixWorld); b.fromBufferAttribute(pos,idx?idx.getX(t+1):t+1).applyMatrix4(o.matrixWorld); c.fromBufferAttribute(pos,idx?idx.getX(t+2):t+2).applyMatrix4(o.matrixWorld);
      const area=new THREE.Triangle(a,b,c).getArea(), k=Math.min(60,Math.ceil(area/40));
      for(let i=0;i<k;i++){ let u=Math.random(), v=Math.random(); if(u+v>1){ u=1-u; v=1-v; } xs.push(a.x+(b.x-a.x)*u+(c.x-a.x)*v); zs.push(a.z+(b.z-a.z)*u+(c.z-a.z)*v); }
    }
  });
  const q=(arr,f)=>{ const s=[...arr].sort((x,y)=>x-y); return s[Math.floor(f*(s.length-1))]; };
  const core={minX:q(xs,.05),maxX:q(xs,.95),minZ:q(zs,.05),maxZ:q(zs,.95)};
  coreCache.set(name,core); return core;
}
function footprintOf(house){
  house.updateMatrixWorld(true);
  const cu=house.userData.custom, box=new THREE.Box3();
  const core=cu?{minX:-cu.w/2,maxX:cu.w/2,minZ:-(cu.shape==='square'?cu.w:cu.d)/2,maxZ:(cu.shape==='square'?cu.w:cu.d)/2}:houseCore(house.userData.house);
  for(const [x,z] of [[core.minX,core.minZ],[core.maxX,core.minZ],[core.minX,core.maxZ],[core.maxX,core.maxZ]]) box.expandByPoint(new THREE.Vector3(x,0,z).applyMatrix4(house.matrixWorld));
  return {minX:box.min.x,maxX:box.max.x,minZ:box.min.z,maxZ:box.max.z};
}
function ghostify(obj){
  obj.traverse(o=>{ if(o.isMesh && !o.userData.isOutline){ o.material=o.material.clone(); o.material.transparent=true; o.material.opacity=.8; o.material.depthWrite=true; /* depth on: the preview shows only the side really facing you; see-through used to show the back side's signs */ } });
  return obj;
}
function startTool(t){
  if(playing) return hud('Nejdřív zastav ■ STOP, pak můžeš stavět.');
  cancelTool(); select(null);
  if(t.kind==='tile'){ tool={...t}; tileGhost.visible=false; controls.mouseButtons.LEFT=-1; controls.mouseButtons.RIGHT=THREE.MOUSE.ROTATE; controls.touches.ONE=-1; drawerSmall(true);   // finger: 1 = paint, 2 = zoom/move the view
    if(paletteTab==='street') setTimeout(renderPalette,0);
    hud(t.id==='erase'?'Guma · tahem myši mažeš silnici, chodník i koleje · pravé tlačítko = otáčet kamerou · Esc = konec':t.id==='track'?'Koleje · táhni myší: kreslí se rovně, zatáčka vznikne, když uhneš o celé pole (potřebuje 2 pole rovně před i za) · pravé tlačítko = otáčet kamerou · Esc = konec':`${t.id==='road'?'Silnice':'Chodník'} · tahem levým tlačítkem kreslíš · pravé tlačítko = otáčet kamerou · Esc = konec`); renderPalette(); return; }
  const obj=ghostify(t.kind==='house'?makeHouse(t.id,t.mode,t.tint,t.expanded):t.kind==='custom'?makeCustomHouse(t.params):makeAsset(t.id));
  tool={...t, ghost:obj, rotation:t.rotation||0, attach:obj.userData.attach}; obj.visible=false; scene.add(obj); drawerSmall(true); placeBar(false);
  hud(t.kind==='custom'?`Pokládáš svůj dům (${customLabel(t.params)}) · klik = položit · R = otočit · Esc = konec`:t.kind==='house'?`Pokládáš dům ${t.id} (${MODE_CZ[t.mode]}) · klik = položit · R/Q/E = otočit · Esc = konec`:`Pokládáš: ${designs?.find(d=>d.ids.includes(t.id))?.name||t.id} · míři na stěnu/střechu/zem · klik = položit · R/Q/E = otočit · Esc = konec`);
  renderPalette();
}
// phone: while a tool is active the palette drawer shrinks so the scene gets the screen
function drawerSmall(on){ if(!TOUCH_UI) return; document.body.classList.toggle('drawerMin',on); }
// finger placing: a tap shows the piece there (red = cannot go there), ✓ puts it down, ↻ turns it, ✕ ends
function placeBar(on){ const b=$('placeBar'); if(b) b.hidden=!on; }
function cancelTool(){
  if(!tool) return;
  if(tool.kind==='tile'){ tool=null; tileGhost.visible=false; controls.mouseButtons.LEFT=THREE.MOUSE.ROTATE; controls.mouseButtons.RIGHT=THREE.MOUSE.PAN; controls.touches.ONE=THREE.TOUCH.ROTATE; drawerSmall(false); hud('Vyber dům nebo díl vlevo.'); renderPalette(); return; }
  scene.remove(tool.ghost); tool.ghost.traverse(o=>{ if(o.isMesh && !o.userData.isOutline) o.material.dispose(); });
  const moving=tool.moving; tool=null; drawerSmall(false); placeBar(false);
  if(moving){ moving.obj.visible=true; }           // cancelled move → object stays where it was
  hud('Vyber dům nebo díl vlevo.'); renderPalette();
}
// p/r are local to the parent item (or world for top-level items); children = parts placed on this item.
function itemOf(obj){
  const u=obj.userData, it=u.kind==='house'?{house:u.house,mode:u.mode,...(u.tint?{tint:u.tint}:{}),...(u.expanded?{expanded:true}:{})}:u.kind==='custom'?{custom:{...u.custom}}:{asset:u.asset};
  it.p=obj.position.toArray(); it.r=obj.rotation.y; if(obj.scale.x<0) it.m=true;   // m = mirrored left↔right
  const kids=obj.children.filter(c=>c.userData.kind); if(kids.length) it.children=kids.map(itemOf);
  return it;
}
function expandHouseItem(it){
  if(!it.house || it.expanded || !['full','turnkey'].includes(it.mode)) return it;
  const struct=new Set(houseIds(it.house,'bare')), pivot=housePivot(it.house);
  const extra=houseIds(it.house,it.mode).filter(id=>!struct.has(id)).map(id=>({asset:id,p:originOf(id).sub(pivot).toArray(),r:0}));
  return {...it,expanded:true,children:[...(it.children||[]),...extra]};
}
function addItem(it,parent=placedRoot){
  it=expandHouseItem(it);
  const obj=makeItem(it); obj.position.set(...it.p); obj.rotation.set(0,it.r,0); obj.scale.set(it.m?-1:1,1,1); parent.add(obj);
  for(const c of it.children||[]) addItem(c,obj);
  return obj;
}
// Put obj (posed in world space) under host, keeping where it is in the world.
function hostUnder(obj,host){ (host||placedRoot).attach(obj); obj.rotation.x=0; obj.rotation.z=0; }
function commitPlacement(){
  if(!tool || !tool.ghost.visible) return;
  if(ORIGINAL_MODE && ['asset','house'].includes(tool.kind) && !tool.snapTarget) return hud('✗ V režimu Postav originál jde díl položit jen na jeho místo (modrá silueta).');
  if(tool.needsHost) return hud('Nejde položit do prázdna: najeď na zeď nebo střechu domu.');
  if(tool.blocked) return hud(tool.kind==='tram'?'Tady už tramvaj stojí — vyber jiné místo na kolejích.':'Sem se dům nevejde (prolnul by se s jiným). Posuň myš jinam.');
  if(tool.kind==='tram'){
    if(!tool.onTrack) return hud('Tramvaj polož na koleje (najeď na ně myší).');
    const obj=addItem({asset:tool.id,p:tool.ghost.position.toArray(),r:tool.ghost.rotation.y}); pushUndo({type:'add',obj}); changed();
    cancelTool(); select(obj); return hud('Tramvaj stojí na kolejích. Stiskni ▶ PLAY. (Další tramvaj = znovu tlačítko vlevo.)');
  }
  const it={...(tool.kind==='house'?{house:tool.id,mode:tool.mode,...(tool.tint?{tint:tool.tint}:{}),...(tool.expanded?{expanded:true}:{})}:tool.kind==='custom'?{custom:{...tool.params}}:{asset:tool.id}), p:tool.ghost.position.toArray(), r:tool.ghost.rotation.y, ...(tool.mirror?{m:true}:{})};
  const host=ORIGINAL_MODE&&tool.snapTarget?null:(tool.hostItem||null);
  if(tool.moving){
    const {obj,before,beforeParent}=tool.moving;
    placedRoot.attach(obj); obj.position.set(...it.p); obj.rotation.set(0,it.r,0); obj.scale.set(it.m?-1:1,1,1); hostUnder(obj,host); obj.visible=true;
    pushUndo({type:'move',obj,before,beforeParent}); tool.moving=null; cancelTool(); select(obj);
  } else {
    if(tool.copyChildren) it.children=tool.copyChildren;      // duplicating a house copies the parts on it
    const obj=addItem(it); hostUnder(obj,host); pushUndo({type:'add',obj});
  }
  changed();
}

// ---------- selection & editing ----------
// facade colours: the house colours of the original + a few more; '' = original
const FACADES=[['','původní'],['#f3c9bd','růžová omítka'],['#efd8b2','béžové kachličky'],['#a8d8c8','mátová'],['#9fbfe0','modrá'],['#f2dc8c','žlutá'],['#f4f0e6','bílá'],['#c6a48e','hnědá'],['#b9b9bd','šedá'],['#55525c','tmavá (plech)'],['#c9735c','cihlová']];
function showFacades(){
  const pop=$('facadePop'); if(!selected||selected.userData.kind!=='house'){ hud('Vyber dům (ťukni na něj), pak 🎨 Fasáda.'); return; }
  pop.innerHTML=FACADES.map(([c,l])=>`<button data-c="${c}" title="${l}" style="background:${c||'linear-gradient(135deg,#f3c9bd,#a8d8c8,#55525c)'}">${c?'':'↺'}</button>`).join('');
  pop.hidden=false;
  pop.querySelectorAll('button').forEach(b=>b.onclick=()=>{ setFacade(b.dataset.c); pop.hidden=true; });
}
function setFacade(c){
  const old=selected, parent=old.parent, u=old.userData, nu=makeHouse(u.house,u.mode,c||undefined,u.expanded);
  nu.position.copy(old.position); nu.rotation.copy(old.rotation); nu.scale.copy(old.scale);
  for(const k of old.children.filter(x=>x.userData.kind)) nu.add(k);
  parent.remove(old); parent.add(nu); pushUndo({type:'replace',old,nu,parent}); select(nu); changed();
  hud(c?'Fasáda přebarvena. (Ctrl+Z vrátí.)':'Původní fasáda.');
}
function updateActionBar(){
  const bar=$('actionBar'); if(!bar) return;
  if(!selected || tool || playing){ bar.hidden=true; $('facadePop').hidden=true; return; }
  $('abFacade').hidden=selected.userData.kind!=='house';
  const b=new THREE.Box3().setFromObject(selected), p=new THREE.Vector3((b.min.x+b.max.x)/2,b.max.y,(b.min.z+b.max.z)/2).project(camera);
  if(p.z>1){ bar.hidden=true; return; }
  const r=renderer.domElement.getBoundingClientRect(), v=$('viewport').getBoundingClientRect();
  bar.hidden=false;
  if(innerWidth<=700) return;           // phone: docked at the bottom by CSS
  bar.style.left=Math.min(Math.max(8,(p.x+1)/2*r.width-bar.offsetWidth/2),r.width-bar.offsetWidth-8)+'px';
  bar.style.top=Math.max(8,(1-p.y)/2*r.height-bar.offsetHeight-14)+'px';
}
function select(obj){
  selected=obj;
  if(TOUCH_UI && obj && !tool) hud('Vybráno · táhni ho prstem = přesunout · tlačítka dole: kopie, otočit, barva, smazat · ťukni jinam = zrušit výběr');
  if(selectionBox){ scene.remove(selectionBox); selectionBox=null; }
  if(obj){ selectionBox=new THREE.BoxHelper(obj,0x00e5ff); scene.add(selectionBox); }
  const u=obj?.userData;
  if(paletteTab==='custom' && $('cApply')) $('cApply').disabled=u?.kind!=='custom';
  $('selInfo').innerHTML=!obj?'Nic.':u.kind==='custom'?`<b>Vlastní dům</b> · ${customLabel(u.custom)} <span class="muted">(změna: vlevo VLASTNÍ → Změnit vybraný)</span>`:u.kind==='house'?`<b>${houseName(u.house)}</b> · ${MODE_CZ[u.mode]} dům`:`<b>${designs?.find(d=>d.ids.includes(u.asset))?.name||u.asset}</b> · ${CATEGORY_CZ[u.category]||u.category}`;
}
function deleteSelected(){ if(!selected) return; const obj=selected, parent=obj.parent; parent.remove(obj); pushUndo({type:'delete',obj,parent}); select(null); changed(); }
function rotateBy(a){
  if(tool?.kind==='tile') return;
  if(ORIGINAL_MODE) return hud('V režimu Postav originál se díly neotáčí — zapadnou samy správně.');
  if(tool){ tool.rotation+=tool.kind==='tram'?Math.PI:a; placeGhost(); return; }
  if(!selected) return; const before=itemOf(selected); selected.rotation.y+=a; pushUndo({type:'move',obj:selected,before,beforeParent:selected.parent}); changed();
}
// M: mirror left↔right (signs read backwards then — that is how a mirror works)
function mirrorToggle(){
  if(ORIGINAL_MODE) return hud('V režimu Postav originál se díly nezrcadlí — stojí jako v originále.');
  if(tool?.kind==='tile'||tool?.kind==='tram') return;
  if(tool){ tool.mirror=!tool.mirror; placeGhost(); return hud(tool.mirror?'Zrcadleno (M znovu = zpět).':'Zrcadlení zrušeno.'); }
  if(!selected) return hud('Vyber dům nebo díl (klik), pak M = zrcadlit.');
  const before=itemOf(selected); selected.scale.x*=-1; pushUndo({type:'move',obj:selected,before,beforeParent:selected.parent}); changed();
  hud(selected.scale.x<0?'Zrcadleno (M znovu = zpět).':'Zrcadlení zrušeno.');
}
// arrow keys: move the selected thing a little, along the screen directions (Shift = 10×); PageUp/PageDown = up/down
function nudge(k,step){
  if(ORIGINAL_MODE) return hud('V režimu Postav originál stojí díl přesně na svém místě — posouvat ho nejde.');
  const o=selected, before=itemOf(o), fwd=new THREE.Vector3(); camera.getWorldDirection(fwd); fwd.y=0; fwd.normalize();
  const right=new THREE.Vector3(-fwd.z,0,fwd.x), d=new THREE.Vector3();
  if(k==='arrowup') d.copy(fwd); if(k==='arrowdown') d.copy(fwd).negate(); if(k==='arrowright') d.copy(right); if(k==='arrowleft') d.copy(right).negate();
  if(k==='pageup') d.set(0,1,0); if(k==='pagedown') d.set(0,-1,0);
  const w=o.getWorldPosition(new THREE.Vector3()).addScaledVector(d,step); o.position.copy(o.parent.worldToLocal(w));
  pushUndo({type:'move',obj:o,before,beforeParent:o.parent}); changed();
}
function moveSelected(){
  if(!selected || tool?.kind==='tile') return; const obj=selected, u=obj.userData;
  startTool(toolFor(obj));
  tool.moving={obj,before:itemOf(obj),beforeParent:obj.parent}; obj.visible=false;
}
function duplicateSelected(){
  if(!selected) return; const obj=selected, u=obj.userData, kids=itemOf(obj).children;
  startTool(toolFor(obj));
  tool.copyChildren=kids; tool.repeat=true;
  hud(`Kopie · klikej, kam chceš další a další kopie · Esc / ✕ = konec`);
}
function frame(box){
  if(box.isEmpty()) return;
  const c=box.getCenter(new THREE.Vector3()), span=Math.max(...box.getSize(new THREE.Vector3()).toArray(),40);
  const dir=camera.position.clone().sub(controls.target).normalize();
  controls.target.copy(c); camera.position.copy(c).add(dir.multiplyScalar(span*1.8));
}
function focusSelected(){ if(selected) frame(new THREE.Box3().setFromObject(selected)); }
function viewAll(){ const b=new THREE.Box3(); b.expandByObject(placedRoot); b.expandByObject(tilesRoot); if(cityRoot) b.expandByObject(cityRoot); if(b.isEmpty()) b.set(new THREE.Vector3(-200,0,-200),new THREE.Vector3(200,200,200)); frame(b); }

// ---------- street tiles (road / sidewalk, 20-grid) ----------
// Road and sidewalk use the ORIGINAL texture of the LittlestTokyo street slab (material of its source mesh): the tile
// top shows a small patch of the dark asphalt / brown paving found there (UV regions measured on ASSET_028, the
// ground slab; heights = the model's road level 0 and curb 3.3). Plain colour only if the slab is missing.
// Road and sidewalk tiles are 40×40 pieces cut out of the original street slab (SLAB_CUTS); colour only for the ghost.
const TILE_LOOK={road:{color:0x4a4f57}, sidewalk:{color:0xc9bfae}};
function setTile(ix,iz,type){
  const key=`${ix},${iz}`, old=tiles.get(key);
  if((old?.type||null)===(type||null)) return null;
  if(old){ tilesRoot.remove(old.mesh); tiles.delete(key); }
  if(type){
    const m=slabCut(type).clone(); { const [x,z]=tileCenter(ix,iz); m.position.set(x,0,z); } m.userData.tile=key;
    tilesRoot.add(m); tiles.set(key,{type,mesh:m});
  }
  return {key,ix,iz,before:old?.type||null,after:type||null};
}

// ---------- tram tracks (Phase 2T: pieces of the ORIGINAL track) ----------
// The grid is the original tram line's grid (Phase2Core.TRACK_GRID). Nothing is drawn here: every piece is cut out of
// the original street slab (ASSET_028: the beige band, its two rails, their black outline). A straight cell is a slice
// of the original straight; a bend is the original corner (2 × 45° with a diagonal) whose arms reach 2.5 cells, so it
// covers the bend cell and two cells of each arm. Poles and wires along the track are the original utility pole and
// its wires. A bend whose arms are not yet two cells long is not drawn (and a stroke that leaves one is undone).
const TG=TRACK_GRID, TDIRS=[[1,0],[0,1],[-1,0],[0,-1]];
const trackSet=()=>new Set(tracks.keys());
let catenary=true;            // original poles + wires along every track (layout.catenary)
const BAND=36.8;              // half width of the original band incl. its outline (band edges at 36 / 34 from the centre)
const STRAIGHT_SRC=40;        // straight pieces are cut from the original straight at x = 40 …
let slabSoups=null; const pieceCache=new Map();
function slabSoup(){           // the slab's triangles per material, in the coordinates of the original model (road level 0)
  if(slabSoups) return slabSoups;
  slabSoups=[];
  const slab=assets.get('ASSET_028'); if(!slab) return slabSoups;
  const o=slab.userData.origin; slab.updateMatrixWorld(true);
  slab.traverse(m=>{
    if(!m.isMesh) return;
    const g=m.geometry.index?m.geometry.toNonIndexed():m.geometry, P=g.attributes.position, N=g.attributes.normal, U=g.attributes.uv;
    const nm=new THREE.Matrix3().getNormalMatrix(m.matrixWorld), v=new THREE.Vector3(), soup={pos:[],nor:[],uv:[],material:m.material,outline:!!m.userData.isOutline};
    for(let i=0;i<P.count;i++){
      v.fromBufferAttribute(P,i).applyMatrix4(m.matrixWorld); soup.pos.push(v.x+o[0],v.y,v.z+o[2]);
      if(N){ v.fromBufferAttribute(N,i).applyMatrix3(nm).normalize(); soup.nor.push(v.x,v.y,v.z); } else soup.nor.push(0,1,0);
      soup.uv.push(U?U.getX(i):0,U?U.getY(i):0);
    }
    slabSoups.push(soup);
  });
  return slabSoups;
}
// triangles of the slab whose three corners pass keep(x,z), cut to the half-planes, moved by toLocal → one mesh per material
function slabPiece(keep, planes, toLocal){
  const g=new THREE.Group();
  for(const s of slabSoup()){
    const sel={pos:[],nor:[],uv:[]};
    for(let t=0;t<s.pos.length/9;t++){
      if(![0,1,2].every(k=>keep(s.pos[t*9+k*3],s.pos[t*9+k*3+2]))) continue;
      sel.pos.push(...s.pos.slice(t*9,t*9+9)); sel.nor.push(...s.nor.slice(t*9,t*9+9)); sel.uv.push(...s.uv.slice(t*6,t*6+6));
    }
    const c=clipSoupXZ(sel,planes); if(!c.pos.length) continue;
    for(let i=0;i<c.pos.length;i+=3){ const [x,z]=toLocal(c.pos[i],c.pos[i+2]); c.pos[i]=x; c.pos[i+2]=z; }
    const geo=new THREE.BufferGeometry();
    geo.setAttribute('position',new THREE.Float32BufferAttribute(c.pos,3)); geo.setAttribute('normal',new THREE.Float32BufferAttribute(c.nor,3)); geo.setAttribute('uv',new THREE.Float32BufferAttribute(c.uv,2));
    const mesh=new THREE.Mesh(geo,s.material); if(s.outline) mesh.userData.isOutline=true; g.add(mesh);
  }
  return g;
}
// straight piece along +x, `len` long, centred on its cell (outer side of the original = -z)
function straightPiece(len){
  const k='S'+len.toFixed(2); if(pieceCache.has(k)) return pieceCache.get(k);
  const x0=STRAIGHT_SRC, z0=TG.z0;
  const p=slabPiece((x,z)=>Math.abs(z-z0)<=BAND, [[-1,0,-x0],[1,0,x0+len]], (x,z)=>[x-x0-len/2, z-z0]);
  pieceCache.set(k,p); return p;
}
// corner piece: corner point at 0, arm A along +x (armA long), arm B along +z (armB long) — exactly the original corner
function cornerPiece(armA, armB){
  const k=`C${armA.toFixed(2)},${armB.toFixed(2)}`; if(pieceCache.has(k)) return pieceCache.get(k);
  const curve=cornerCurve(700,700), near=(u,w)=>{ let best=Infinity;
    for(let i=1;i<curve.length;i++){ const [ax,az]=curve[i-1], [bx,bz]=curve[i], dx=bx-ax, dz=bz-az, L2=dx*dx+dz*dz;
      const t=L2?Math.min(Math.max(((u-ax)*dx+(w-az)*dz)/L2,0),1):0; best=Math.min(best,Math.hypot(u-ax-dx*t,w-az-dz*t)); }
    return best; };
  const p=slabPiece((x,z)=>near(x-TG.x0,z-TG.z0)<=BAND, [[1,0,TG.x0+armA],[0,1,TG.z0+armB]], (x,z)=>[x-TG.x0, z-TG.z0]);
  pieceCache.set(k,p); return p;
}
const armLen=d=>2.5*(d[0]?TG.sx:TG.sz);
function trackVisual(cx,cz,corners){
  const g=new THREE.Group(), set=trackSet(), [x,z]=cellCenter([cx,cz]), role=corners.roles.get(`${cx},${cz}`);
  g.position.set(x,0,z);
  if(role){
    if(role.role==='bend'){ const p=cornerPiece(armLen(role.dA),armLen(role.dB)).clone(); p.rotation.y=Math.atan2(-role.dA[1],role.dA[0]); g.add(p); }
    return g;                                            // arm cells are part of the corner piece
  }
  const ds=TDIRS.filter(([dx,dz])=>set.has(`${cx+dx},${cz+dz}`));
  if(ds.length===2 && ds[0][0]!==-ds[1][0]) return g;   // bend with arms shorter than 2 cells: not drawn yet
  const alongX=!ds.length||ds.some(d=>d[0]), alongZ=ds.some(d=>d[1]);
  if(alongX) g.add(straightPiece(TG.sx).clone());
  if(alongZ){ const p=straightPiece(TG.sz).clone(); p.rotation.y=Math.PI/2; g.add(p); }   // +π/2 keeps the outer side on -x, as on the original
  return g;
}
// The original utility pole (ASSET_202 with its crossarms, insulators, lamp…) and its three wires (ASSET_1411–1413).
const POLE_PARTS=['ASSET_202','ASSET_838','ASSET_933','ASSET_944','ASSET_1033','ASSET_1072','ASSET_1081','ASSET_1291','ASSET_1310','ASSET_1356','ASSET_1357','ASSET_1387','ASSET_1396','ASSET_1423','ASSET_1424','ASSET_1425','ASSET_1426','ASSET_1427','ASSET_1428','ASSET_1429','ASSET_1438','ASSET_1440','ASSET_1443','ASSET_1444'];
const POLE_BASE=[-209,-280], WIRES=['ASSET_1411','ASSET_1412','ASSET_1413'];
const POLE_SIDE=56;            // pole this far beside the track centre: clear of the 87-wide tram
const WIRE_ARM=31, WIRE_BACK=27; // the pole's two crossarms: insulators 31 ahead / 27 behind the pole (along its line)
let poleModel, wireModels;
function poleKit(){
  if(poleModel!==undefined) return poleModel;
  poleModel=null; if(!POLE_PARTS.every(id=>assets.has(id))||!WIRES.every(id=>assets.has(id))) return null;
  const lift=originalLift(); poleModel=new THREE.Group();
  for(const id of POLE_PARTS){ const n=assets.get(id), o=n.userData.origin, c=n.clone(); c.position.set(o[0]-POLE_BASE[0],o[1]+lift,o[2]-POLE_BASE[1]); poleModel.add(c); }
  // each wire as a unit along +x from its pole end (0) to its far end (1): placed by stretching between two poles
  wireModels=WIRES.map(id=>{
    const n=assets.get(id), o=n.userData.origin, c=n.clone(); c.position.set(o[0],o[1]+lift,o[2]);
    const b=new THREE.Box3().setFromObject(c), w=new THREE.Group(), inner=new THREE.Group();
    c.position.x-=b.min.x; c.position.z=0; inner.add(c); inner.scale.x=1/(b.max.x-b.min.x); w.add(inner);
    return {model:w, attach:[b.min.x-POLE_BASE[0], (o[2]-POLE_BASE[1])]};   // where it leaves the pole (along, across)
  });
  return poleModel;
}
function buildPoles(corners){
  polesRoot.clear();
  if(!catenary || !tracks.size || !poleKit()) return;
  const set=trackSet(), poles=new Map();
  const put=(k,x,z,dir)=>{ const m=poleModel.clone(), ry=Math.atan2(-dir[1],dir[0]); m.position.set(x,0,z); m.rotation.y=ry; polesRoot.add(m); poles.set(k,{x,z,ry}); };
  for(const k of set){
    const [cx,cz]=k.split(',').map(Number), role=corners.roles.get(k);
    if(role){                                            // a corner keeps the original's pole where it stands (and its mirror on arm B)
      if(role.role!=='bend') continue;
      const {dA,dB}=role, [ox,oz]=cellCenter([cx,cz]), at=(a,b)=>[ox+dA[0]*a+dB[0]*b, oz+dA[1]*a+dB[1]*b];
      const pa=POLE_BASE[0]-TG.x0, pb=POLE_BASE[1]-TG.z0;     // (110, -34) in the corner's frame
      put(`${cx+dA[0]},${cz+dA[1]}`,...at(pa,pb),dA); put(`${cx+dB[0]},${cz+dB[1]}`,...at(pb,pa),dB);
      continue;
    }
    const ds=TDIRS.filter(([dx,dz])=>set.has(`${cx+dx},${cz+dz}`)); if(ds.length>2 || ds.length===2&&ds[0][0]!==-ds[1][0]) continue;
    const alongX=!ds.length||ds.some(d=>d[0]); if((alongX?cx:cz)%3!==0) continue;
    const [x,z]=cellCenter([cx,cz]);
    put(k, alongX?x:x-POLE_SIDE, alongX?z-POLE_SIDE:z, alongX?[1,0]:[0,1]);   // outer side like the original: -z / -x
  }
  // wires: from each pole both ways along the track to the next pole (each pair once), straight like real power lines,
  // from the insulators of the crossarm that faces the other pole; sorted across the line so the three never cross
  const done=new Set();
  for(const [k,p] of poles){
    const c0=k.split(',').map(Number);
    for(const first of trackNeighbours(set,c0)){
      let prev=c0, cur=first;
      for(let i=0;i<12;i++){
        const kk=`${cur[0]},${cur[1]}`, q=poles.get(kk);
        if(q){
          const pair=[k,kk].sort().join('|');
          if(!done.has(pair)){ done.add(pair);
            const u=[q.x-p.x,q.z-p.z], perp=[-u[1],u[0]];
            const ends=(pp,toward)=>{ const c=Math.cos(pp.ry), s=Math.sin(pp.ry), along=(c*toward[0]-s*toward[1])>=0?WIRE_ARM:-WIRE_BACK;
              return wireModels.map(w=>{ const ac=w.attach[1]; return [pp.x+along*c+ac*s, pp.z-along*s+ac*c]; }).sort((m,n)=>(m[0]*perp[0]+m[1]*perp[1])-(n[0]*perp[0]+n[1]*perp[1])); };
            const A=ends(p,u), Bq=ends(q,[-u[0],-u[1]]);
            for(let i=0;i<wireModels.length;i++){
              const w=wireModels[i], a=A[i], b=Bq[i];
              const L=Math.hypot(b[0]-a[0],b[1]-a[1]); if(L<1) continue;
              const m=w.model.clone(); m.position.set(a[0],0,a[1]); m.scale.x=L; m.rotation.y=Math.atan2(-(b[1]-a[1]),b[0]-a[0]); polesRoot.add(m);
            }
          }
          break;
        }
        const nx=trackStep(set,prev,cur); if(!nx||(nx[0]===prev[0]&&nx[1]===prev[1])) break;
        prev=cur; cur=nx;
      }
    }
  }
}
function refreshAllTracks(){
  const corners=trackCorners(trackSet());
  for(const k of [...tracks.keys()]){ const [x,z]=k.split(',').map(Number); tilesRoot.remove(tracks.get(k)); const v=trackVisual(x,z,corners); tracks.set(k,v); tilesRoot.add(v); }
  buildPoles(corners);
}
function setTrack(cx,cz,on){
  const key=`${cx},${cz}`, before=tracks.has(key), after=!!on;
  if(before===after) return null;
  if(before){ tilesRoot.remove(tracks.get(key)); tracks.delete(key); }
  else tracks.set(key,new THREE.Group());
  if(!batchTracks) refreshAllTracks();
  return {track:true,cx,cz,before,after};
}
let batchTracks=false;
function withTrackBatch(fn){ batchTracks=true; try{ fn(); } finally{ batchTracks=false; refreshAllTracks(); } }
const trackProblemKeys=()=>new Set(trackCorners(trackSet()).problems.map(p=>`${p.why}@${p.cell}`));
const groundPoint=()=>ray.ray.intersectPlane(new THREE.Plane(new THREE.Vector3(0,1,0),0),new THREE.Vector3());
function tileUnderPointer(){ const p=groundPoint(); return p?tileAt(p.x,p.z):null; }
function cellUnderPointer(){ const p=groundPoint(); return p?cellAt(p.x,p.z):null; }
let paintStroke=null; const fingers=new Set();   // pointers currently down (2 fingers = view gesture)
function paintAt(){
  if(tool.id==='track') return paintTrack();
  const t=tileUnderPointer(); if(!t) return;
  tileGhost.scale.set(1,1,1); tileGhost.visible=true; { const [x,z]=tileCenter(...t); tileGhost.position.set(x,0.5,z); }
  tileGhost.material.color.set(tool.id==='erase'?0xff5050:TILE_LOOK[tool.id]?.color??0x6b5d50);
  if(!paintStroke) return;
  if(tool.id==='erase'){ const c=cellUnderPointer(), ch=c&&setTrack(c[0],c[1],false); if(ch) paintStroke.push(ch); }
  // Fill every tile between the previous and the current pointer position — fast drags skip pointer events.
  const [x0,z0]=paintStroke.last||t, steps=Math.max(Math.abs(t[0]-x0),Math.abs(t[1]-z0),1);
  const type=tool.id==='erase'?null:tool.id, put=(x,z)=>{ const ch=setTile(x,z,type); if(ch) paintStroke.push(ch); };
  let px=x0, pz=z0;
  for(let i=0;i<=steps;i++){
    const x=Math.round(x0+(t[0]-x0)*i/steps), z=Math.round(z0+(t[1]-z0)*i/steps);
    if(x!==px && z!==pz) put(x,pz);                 // diagonal step: add the side tile so the street stays connected
    put(x,z); px=x; pz=z;
  }
  paintStroke.last=t;
}
// Tracks are drawn as with a ruler (Phase2Core.trackStroke): mouse wobble stays on the line,
// moving a whole cell sideways makes one clean bend.
function paintTrack(){
  const c=cellUnderPointer(); if(!c) return;
  const [gx,gz]=cellCenter(c); tileGhost.visible=true; tileGhost.scale.set(TG.sx/TILE,1,TG.sz/TILE); tileGhost.position.set(gx,0.5,gz); tileGhost.material.color.set(0xb5967a);
  if(!paintStroke) return;
  const r=trackStroke(paintStroke.trackState,c); paintStroke.trackState=r.state;
  for(const [x,z] of r.cells){ const ch=setTrack(x,z,true); if(ch) paintStroke.push(ch); }
}

// Whole-scene snapshot used by "clear"-type actions (Nová čtvrť, Původní Tokio) so they can be undone and redone.
function snapshotScene(){ return {objs:[...placedRoot.children], tiles:tileList(), tracks:trackList(), city:cityInfo?.seed??null}; }
function restoreScene(sn){
  if((sn.city??null)!==(cityInfo?.seed??null)) setCity(sn.city??null);
  placedRoot.clear(); for(const t of tileList()) setTile(t[0],t[1],null);
  withTrackBatch(()=>{ for(const [x,z] of trackList()) setTrack(x,z,false); for(const [x,z] of sn.tracks||[]) setTrack(x,z,true); });
  for(const o of sn.objs) placedRoot.add(o); for(const t of sn.tiles||[]) setTile(t[0],t[1],t[2]);
}
function undo(){
  if(playing) return;
  const a=undoStack.pop(); if(!a) return hud('Není co vrátit.');
  if(a.type==='add'){ a.parent=a.obj.parent; a.parent.remove(a.obj); }
  if(a.type==='delete') a.parent.add(a.obj);
  if(a.type==='replace'){ for(const k of a.nu.children.filter(c=>c.userData.kind)) a.old.add(k); a.parent.remove(a.nu); a.parent.add(a.old); }
  if(a.type==='move'){ a.after={p:a.obj.position.toArray(),r:a.obj.rotation.y,m:a.obj.scale.x<0,parent:a.obj.parent}; a.beforeParent.add(a.obj); a.obj.position.set(...a.before.p); a.obj.rotation.set(0,a.before.r,0); a.obj.scale.set(a.before.m?-1:1,1,1); }
  if(a.type==='clear'){ a.afterScene=snapshotScene(); restoreScene({objs:a.objs,tiles:a.tiles,tracks:a.tracks,city:a.city}); }
  if(a.type==='tiles') withTrackBatch(()=>{ for(const ch of [...a.changes].reverse()){ if(ch.track) setTrack(ch.cx,ch.cz,ch.before); else setTile(ch.ix,ch.iz,ch.before); } });
  redoStack.push(a); select(null); changed(); hud('Vráceno zpět. (Ctrl+Shift+Z = znovu)');
}
function redo(){
  if(playing) return;
  const a=redoStack.pop(); if(!a) return hud('Není co zopakovat.');
  if(a.type==='add') a.parent.add(a.obj);
  if(a.type==='delete') a.parent.remove(a.obj);
  if(a.type==='replace'){ for(const k of a.old.children.filter(c=>c.userData.kind)) a.nu.add(k); a.parent.remove(a.old); a.parent.add(a.nu); }
  if(a.type==='move'){ a.after.parent.add(a.obj); a.obj.position.set(...a.after.p); a.obj.rotation.set(0,a.after.r,0); a.obj.scale.set(a.after.m?-1:1,1,1); }
  if(a.type==='clear') restoreScene(a.afterScene);
  if(a.type==='tiles') withTrackBatch(()=>{ for(const ch of a.changes){ if(ch.track) setTrack(ch.cx,ch.cz,ch.after); else setTile(ch.ix,ch.iz,ch.after); } });
  undoStack.push(a); select(null); changed(); hud('Zopakováno.');      // keep the rest of the redo history
}

// ---------- PLAY / STOP ----------
// 1) Everything that moves in the original model (birds, the character, the cat, fans, wires…) replays its original
//    animation at the place where it was put: part.matrix = base · M_src(0)⁻¹ · M_src(t), M_src = world matrix of the
//    part's source mesh in the animated LittlestTokyo.glb. 2) Trams ignore their original route and drive on the
//    track tiles the player painted (Phase2Core.trackStep), turning back at dead ends.
let playing=false, animSource=null, animMixer=null;
const srcMeshes=new Map(), animatedSrc=new Set(), srcM0=new Map(), srcDelta=new Map();
let playParts=[], trams=[];
const srcNameOf=part=>{ const m=/^T__(.+?)(__K\d+)?$/.exec(part.name||''); return m?m[1]:null; };
function initAnimationSource(source){
  animSource=source.scene; if(!source.animations?.length) return;
  animMixer=new THREE.AnimationMixer(animSource); source.animations.forEach(c=>animMixer.clipAction(c).play());
  animSource.traverse(o=>{ if(o.isMesh) srcMeshes.set(o.name,o); });
  const at=t=>{ animMixer.setTime(t); animSource.updateMatrixWorld(true); return new Map([...srcMeshes].map(([n,o])=>[n,o.matrixWorld.clone()])); };
  const base=at(0);
  for(const t of [1.3,2.7,4.1,5.5,6.9,8.3]){ const m=at(t); for(const [n,M] of m) if(M.elements.some((v,i)=>Math.abs(v-base.get(n).elements[i])>1e-4)) animatedSrc.add(n); }
  for(const [n,M] of base) srcM0.set(n,M.clone().invert());
  animMixer.setTime(0); animSource.updateMatrixWorld(true);
}
function tramOf(item){ const node=item.children.find(c=>!c.userData.kind); return node?.userData.whole==='TRAM'?node:null; }
const tramAssetId=()=>[...assets.values()].find(n=>n.userData.whole==='TRAM')?.name;
const tramForward=()=>{ const s=assets.get(tramAssetId())?.userData.size||[1,1,2]; return s[2]>=s[0]?0:-Math.PI/2; };   // long side = driving direction
function nearestTrackCell(x,z,maxCells){
  let best=null, bd=Infinity;
  for(const k of tracks.keys()){ const c=k.split(',').map(Number), [px,pz]=cellCenter(c), d=Math.hypot(px-x,pz-z); if(d<bd){ bd=d; best=c; } }
  return bd<=maxCells*TG.sx?best:null;
}
function startPlay(){
  cancelTool(); select(null); playing=true; playParts=[]; trams=[]; if(typeof cityPlayStart==='function') cityPlayStart();
  if(animMixer){ animMixer.setTime(0); }
  const set=trackSet(), fo=tramForward();
  placedRoot.traverse(o=>{
    if(!o.userData.kind || !tramOf(o)) return;
    const wp=o.getWorldPosition(new THREE.Vector3()), cur=nearestTrackCell(wp.x,wp.z,1.5);
    const tr={obj:o, saved:{p:o.position.clone(), r:o.rotation.y, parent:o.parent}, cur, prev:null, next:null, path:null, d:0, wait:0, fo};
    if(cur){
      // leave the cell in the direction the tram is facing
      const h=o.rotation.y-fo, fx=Math.sin(h), fz=Math.cos(h);
      const nb=trackNeighbours(set,cur).sort((a,b)=>((b[0]-cur[0])*fx+(b[1]-cur[1])*fz)-((a[0]-cur[0])*fx+(a[1]-cur[1])*fz));
      tr.next=nb[0]||null; if(tr.next) tr.path=trackPath(cur,null,tr.next,set);
    }
    trams.push(tr);
  });
  placedRoot.traverse(o=>{
    if(!o.isMesh) return;
    const item=itemAt(o); if(item && tramOf(item) && trams.some(t=>t.obj===item&&t.path)) return;   // on painted tracks: driven by tick; otherwise its original ride
    const src=srcNameOf(o); if(!src || !animatedSrc.has(src)) return;
    o.updateMatrix(); o.userData.playBase=o.matrix.clone(); o.matrixAutoUpdate=false; playParts.push([o,src]);
  });
  const onTrack=trams.filter(t=>t.path).length;
  hud(`▶ Hraje · ${playParts.length} pohyblivých dílů${cityTrams.length?` · ve městě jezdí ${cityTrams.length} tramvají`:''} · tramvají na tvých kolejích: ${onTrack}/${trams.length}${onTrack<trams.length?' (ostatní jedou svou původní trasou)':''} · STOP = zpět do stavění`);
  $('playBtn').textContent='■ STOP'; $('playBtn').classList.add('active');
}
function stopPlay(){
  playing=false; if(typeof cityPlayStop==='function') cityPlayStop();
  for(const [o] of playParts){ o.matrixAutoUpdate=true; o.updateMatrix(); delete o.userData.playBase; }
  for(const t of trams){ t.saved.parent.add(t.obj); t.obj.position.copy(t.saved.p); t.obj.rotation.set(0,t.saved.r,0); }
  playParts=[]; trams=[];
  $('playBtn').textContent='▶ PLAY'; $('playBtn').classList.remove('active'); hud('Zastaveno. Můžeš dál stavět.');
}
function togglePlay(){ if(playing) stopPlay(); else startPlay(); }
const TRAM_SPEED=70;   // world units per second
const sameCell=(a,b)=>!!a&&!!b&&a[0]===b[0]&&a[1]===b[1];
// A tram (almost two cells long) holds the cell behind it, its cell and the cell ahead. It may enter the next cell
// only when that cell and the one after it are free of every other tram — so trams never touch, head-on or in a row.
const holds=t=>[t.prev,t.cur,t.next].filter(Boolean);
const blockedBy=(me,cells)=>trams.find(t=>t!==me&&t.path&&holds(t).some(h=>cells.some(c=>sameCell(c,h))));
function tick(dt){
  cityTick(dt);
  if(animMixer && playParts.length){
    animMixer.update(dt); animSource.updateMatrixWorld(true);
    for(const n of animatedSrc){ const o=srcMeshes.get(n); srcDelta.set(n,srcM0.get(n).clone().multiply(o.matrixWorld)); }
    for(const [o,src] of playParts) o.matrix.multiplyMatrices(o.userData.playBase,srcDelta.get(src));
  }
  const set=trackSet();
  for(const tr of trams){
    if(!tr.path) continue;
    if(tr.obj.parent!==placedRoot) placedRoot.attach(tr.obj);
    tr.d+=dt*TRAM_SPEED;
    while(tr.d>=tr.path.length){
      const after=trackStep(set,tr.cur,tr.next)||tr.cur;
      const other=blockedBy(tr,[tr.next,after]);
      if(other){                                     // wait; if both wait for each other, the earlier-placed one turns back
        tr.d=tr.path.length; tr.wait+=dt;
        const deadlock=other.wait>0 && trams.indexOf(tr)<trams.indexOf(other);
        if(tr.wait>1.5 && (deadlock||tr.wait>6)){
          const back=tr.prev||trackNeighbours(set,tr.cur).find(c=>!sameCell(c,tr.next));
          if(back){ tr.path=trackPath(tr.cur,tr.next,back,set); tr.prev=tr.next; tr.next=back; tr.d=0; tr.wait=0; }
        }
        break;
      }
      tr.wait=0; tr.d-=tr.path.length;
      tr.prev=tr.cur; tr.cur=tr.next; tr.next=after;
      tr.path=trackPath(tr.cur,tr.prev,tr.next,set);
    }
    const p=tr.path.at(tr.d); tr.obj.position.x=p.x; tr.obj.position.z=p.z; tr.obj.rotation.y=p.heading+tr.fo;
  }
}

// ---------- persistence ----------
function tileList(){ return [...tiles.entries()].map(([k,t])=>{ const [x,z]=k.split(',').map(Number); return [x,z,t.type]; }); }
const trackList=()=>[...tracks.keys()].map(k=>k.split(',').map(Number));
function layout(){ return {version:1, catalog:CATALOG_URL, items:placedRoot.children.map(itemOf), tileSize:TILE, tileOrigin:[TILE_OX,TILE_OZ], tiles:tileList(), tracks:trackList(), trackGrid:2, catenary, ...(cityInfo?{city:{seed:cityInfo.seed}}:{})}; }
function changed(){
  updateProgress();
  try{ localStorage.setItem(AUTOSAVE_KEY,JSON.stringify(layout())); }catch{}
  let h=0, onHouse=0, loose=0;
  placedRoot.traverse(o=>{ const u=o.userData; if(u.kind==='house'||u.kind==='custom') h++; else if(u.kind==='asset'){ if(o.parent===placedRoot) loose++; else onHouse++; } });
  const tl=tileList(), road=tl.filter(t=>t[2]==='road').length, walk=tl.filter(t=>t[2]==='sidewalk').length, rails=tracks.size;
  $('sceneInfo').innerHTML=`${h} domů · ${onHouse} dílů na domech · ${loose} samostatných dílů<br>${road} polí silnice · ${walk} chodníku · ${rails} polí kolejí<br><span class="muted">automaticky uloženo v prohlížeči</span>`;
}
function applyLayout(l){
  // own road-kit shapes from before Phase 2U are gone (everything is cut from the original now): drop them
  let dropped=0; const prune=items=>(items||[]).filter(it=>{ if(REMOVED_KIT.has(it.asset)){ dropped++; return false; } if(it.children) it.children=prune(it.children); return true; });
  l={...l, items:prune(l.items)};
  const errors=validateLayout(l,{assets:new Set(assets.keys()),houses:new Set(houses.keys())});
  if(errors.length) throw new Error(errors.slice(0,5).join('; '));
  placedRoot.clear(); for(const k of [...tiles.keys()]){ const [x,z]=k.split(',').map(Number); setTile(x,z,null); }
  withTrackBatch(()=>{ for(const [x,z] of trackList()) setTrack(x,z,false); }); undoStack.length=0; redoStack.length=0; select(null);
  for(const it of l.items) addItem(it);
  // older layouts: tracks as 20-grid tiles, or 120-grid cells (before Phase 2T) → cells of the original track grid
  const ts=l.tileSize||20, cells=new Set(), old=(x,z)=>cells.add(cellAt(x,z).join(','));
  for(const t of l.tiles||[]){ if(t[2]==='track') old((t[0]+0.5)*ts,(t[1]+0.5)*ts); else { const o=l.tileOrigin||[0,0]; setTile(...tileAt(o[0]+(t[0]+0.5)*ts,o[1]+(t[1]+0.5)*ts),t[2]); } }
  for(const [x,z] of l.tracks||[]){ if(l.trackGrid===2) cells.add(`${x},${z}`); else old((x+0.5)*120,(z+0.5)*120); }
  catenary=l.catenary!==false;
  if((l.city?.seed??null)!==(cityInfo?.seed??null)) setCity(l.city?.seed??null);
  withTrackBatch(()=>{ for(const k of cells) setTrack(...k.split(',').map(Number),true); });
  changed();
  if(dropped) hud(`Odstraněno ${dropped} starých vlastních kusů silnice (čáry, přechody, vpusti) – použij originální díly z ULICE.`);
}
function saveFile(){
  const blob=new Blob([JSON.stringify(layout(),null,1)],{type:'application/json'}), a=document.createElement('a');
  a.href=URL.createObjectURL(blob); a.download='tokyo-ctvrt.json'; a.click(); setTimeout(()=>URL.revokeObjectURL(a.href),1000);
  hud('Čtvrť uložena do souboru tokyo-ctvrt.json');
}
function loadFile(file){
  file.text().then(t=>{ applyLayout(JSON.parse(t)); hud(`Načteno: ${placedRoot.children.length} položek`); }).catch(e=>hud(`Soubor nejde načíst: ${e.message}`));
}
// ---------- "Postav originál" mode (builder.html?mode=original) ----------
// A separate learning game: rebuild LittlestTokyo from the parts. Every piece of the original is a TARGET (its design +
// place). A translucent silhouette shows where things go, a part dropped near a matching free target snaps exactly
// into it (✓), and the progress counts filled targets. 100 % = exact replica of the original.
const SNAP_DIST=45;
let targets=[], targetsByKey=new Map(), silhouette=null, doneKeys=new Map(), origLift=0;
function originalLift(){
  const street=[...assets.values()].filter(n=>n.userData.house==='STREET'&&!comboMembers.has(n.name));
  return -Math.min(...street.filter(n=>n.userData.category==='road').map(n=>n.userData.origin[1]),...[...houses.keys()].map(n=>housePivot(n).y));
}
const designKeyOf=new Map();
function itemKey(o){ const u=o.userData; return u.kind==='house'?'H:'+u.house:u.kind==='asset'?(designKeyOf.get(u.asset)||'A:'+u.asset):null; }
function buildTargets(){
  designs.forEach((d,i)=>d.ids.forEach(id=>designKeyOf.set(id,'D'+i)));
  origLift=originalLift();
  const add=(key,spec,pos)=>{ const t={i:targets.length,key,spec,pos:new THREE.Vector3(...pos)}; targets.push(t); if(!targetsByKey.has(key)) targetsByKey.set(key,[]); targetsByKey.get(key).push(t); };
  for(const name of houses.keys()){
    const p=housePivot(name); add('H:'+name,{kind:'house',id:name,mode:'bare'},[p.x,p.y+origLift,p.z]);
    const struct=new Set(houseIds(name,'bare'));
    for(const id of houseIds(name,'full')) if(!struct.has(id)){ const o=originOf(id); add(designKeyOf.get(id)||'A:'+id,{kind:'asset',id},[o.x,o.y+origLift,o.z]); }
  }
  for(const n of assets.values()) if(n.userData.house==='STREET'&&!comboMembers.has(n.name)&&!n.userData.kit){ const o=n.userData.origin; add(designKeyOf.get(n.name)||'A:'+n.name,{kind:'asset',id:n.name},[o[0],o[1]+origLift,o[2]]); }
}
function buildSilhouette(){
  const mat=new THREE.MeshBasicMaterial({color:0x4f6bd8,transparent:true,opacity:0.22,depthWrite:false});   // blue-grey ghost, readable on the light ground
  silhouette=new THREE.Group(); silhouette.name='SILHOUETTE';
  for(const t of targets){
    const o=t.spec.kind==='house'?makeHouse(t.spec.id,'bare'):makeAsset(t.spec.id);
    o.position.copy(t.pos); o.traverse(m=>{ if(m.isMesh){ if(m.userData.isOutline) m.visible=false; else m.material=mat; m.raycast=()=>{}; } });
    silhouette.add(o);
  }
  scene.add(silhouette);
}
// nearest free target of this kind of thing within reach of world position p
function findTarget(key,p,except){
  let best=null, bd=SNAP_DIST;
  for(const t of targetsByKey.get(key)||[]){ if(t.filledBy&&t.filledBy!==except) continue; const d=t.pos.distanceTo(p); if(d<bd){ bd=d; best=t; } }
  return best;
}
function snapGhostToTarget(){
  if(!ORIGINAL_MODE||!tool||!['asset','house'].includes(tool.kind)) return;
  const key=tool.kind==='house'?'H:'+tool.id:(designKeyOf.get(tool.id)||'A:'+tool.id);
  const t=findTarget(key,tool.ghost.position,tool.moving?.obj);
  tool.snapTarget=t; tool.offTarget=false;
  const tintGhost=c=>tool.ghost.traverse(o=>{ if(o.isMesh&&!o.userData.isOutline){ if(!o.userData.c0) o.userData.c0=o.material.color.clone(); o.material.color.copy(c||o.userData.c0); } });
  if(t){ tool.ghost.position.copy(t.pos); tool.ghost.rotation.set(0,0,0); tool.ghost.scale.set(1,1,1); tool.needsHost=false; tool.blocked=false; tintGhost(null); hud('✓ Sem to patří — klikni a zapadne to na místo.'); }
  else { tool.offTarget=true; tintGhost(new THREE.Color(1,0.35,0.35)); hud((targetsByKey.get(key)||[]).some(x=>!x.filledBy)?'✗ Tady to nepatří — najeď na modrou siluetu tohoto dílu (nebo 💡 Další díl).':'✓ Tento díl už je celý postavený — vyber jiný.'); }
}
function snapObjectToTarget(o){
  if(!ORIGINAL_MODE) return true;
  const key=itemKey(o); if(!key) return true;
  const t=findTarget(key,o.getWorldPosition(new THREE.Vector3()),o); if(!t) return false;
  placedRoot.attach(o); o.position.copy(t.pos); o.rotation.set(0,0,0); o.scale.set(1,1,1);
  hud('✓ Zapadlo na původní místo.'); return true;
}
// recount which targets are filled (robust to undo/redo/delete: computed from what really stands where)
function updateProgress(){
  if(!ORIGINAL_MODE) return;
  for(const t of targets) t.filledBy=null;
  doneKeys=new Map();
  placedRoot.traverse(o=>{
    const key=itemKey(o); if(!key) return;
    const w=o.getWorldPosition(new THREE.Vector3());
    const t=(targetsByKey.get(key)||[]).find(t=>!t.filledBy&&t.pos.distanceTo(w)<0.5);
    if(t){ t.filledBy=o; doneKeys.set(key,(doneKeys.get(key)||0)+1); }
  });
  const done=targets.filter(t=>t.filledBy).length, pct=Math.floor(done/targets.length*100);
  $('origProgress').innerHTML=`<b>Postaveno ${done} / ${targets.length}</b> (${pct} %)<div class="bar"><i style="width:${done/targets.length*100}%"></i></div>`;
  if(done===targets.length && targets.length) hud('🎉 HOTOVO! Postavil jsi přesnou repliku Littlest Tokyo.');
  if(silhouette) silhouette.children.forEach((s,i)=>{ s.visible=$('silToggle').checked && !targets[i].filledBy; });
}
// 💡: show the next missing piece (houses first, then from the ground up) and pick it up
function nextHint(){
  const miss=targets.filter(t=>!t.filledBy).sort((a,b)=>(a.spec.kind==='house'?0:1)-(b.spec.kind==='house'?0:1)||a.pos.y-b.pos.y);
  if(!miss.length) return hud('Všechno je postavené!');
  const t=miss[0]; frame(new THREE.Box3().setFromCenterAndSize(t.pos.clone().add(new THREE.Vector3(0,20,0)),new THREE.Vector3(120,120,120)));
  startTool(t.spec.kind==='house'?{kind:'house',id:t.spec.id,mode:'bare'}:{kind:'asset',id:t.spec.id});
  hud(`💡 Další díl: ${t.spec.kind==='house'?houseName(t.spec.id)+' (stavba)':'drží ho myš'} — najeď na bílou siluetu a klikni.`);
}
function renderReference(){
  // the finished original, rendered from the catalog, as the picture to follow
  const g=new THREE.Group(); for(const t of targets){ const o=t.spec.kind==='house'?makeHouse(t.spec.id,'bare'):makeAsset(t.spec.id); o.position.copy(t.pos); g.add(o); }
  const s=new THREE.Scene(); s.background=new THREE.Color(0xb9dcd6); s.add(new THREE.HemisphereLight(0xffffff,0x6b7280,1.2)); const d=new THREE.DirectionalLight(0xffffff,1.1); d.position.set(4,8,5); s.add(d); s.add(g);
  const r=new THREE.WebGLRenderer({antialias:true,preserveDrawingBuffer:true}); r.setSize(360,300); r.outputEncoding=THREE.sRGBEncoding;
  const b=new THREE.Box3().setFromObject(g), c=b.getCenter(new THREE.Vector3()), sp=b.getSize(new THREE.Vector3()).length();
  const cam=new THREE.PerspectiveCamera(36,1.2,1,9000); cam.position.copy(c).add(new THREE.Vector3(0.9,0.6,1).normalize().multiplyScalar(sp*0.95)); cam.lookAt(c); r.render(s,cam);
  $('origRef').src=r.domElement.toDataURL('image/png'); r.dispose();
}
function initOriginalMode(){
  buildTargets(); buildSilhouette(); renderReference();
  $('silToggle').onchange=updateProgress; $('hintBtn').onclick=nextHint; $('refToggle').onclick=()=>$('origRef').classList.toggle('big');
  frame(new THREE.Box3().setFromObject(silhouette));
  hud('🎓 Postav originál: modrá silueta ukazuje, kam co patří. Vezmi díl vlevo (nebo 💡 Další díl) a polož ho do siluety — zapadne sám.');
}

// "Původní Tokio": the original LittlestTokyo rebuilt from the catalog — the five houses (full) where they stood,
// plus every street asset (ground slab with roads, tram, trees, poles, cones…) at its original place. Undoable.
function originalTokyo(){
  if(playing) stopPlay();
  cancelTool(); const prevCity=cityInfo?.seed??null; clearCity();
  const objs=[...placedRoot.children], saved=tileList(), savedTracks=trackList();
  placedRoot.clear(); for(const t of saved) setTile(t[0],t[1],null); for(const [x,z] of savedTracks) setTrack(x,z,false);
  // the original model stands ~200 units below the builder ground: lift the whole city so its lowest street level is y=0
  const street=[...assets.values()].filter(n=>n.userData.house==='STREET'&&!comboMembers.has(n.name));
  const lift=-Math.min(...street.filter(n=>n.userData.category==='road').map(n=>n.userData.origin[1]),...[...houses.keys()].map(n=>housePivot(n).y));
  for(const name of houses.keys()){ const p=housePivot(name); addItem({house:name,mode:'full',p:[p.x,p.y+lift,p.z],r:0}); }
  for(const n of street){ const o=n.userData.origin; addItem({asset:n.name,p:[o[0],o[1]+lift,o[2]],r:0}); }
  pushUndo({type:'clear',objs,tiles:saved,tracks:savedTracks,city:prevCity}); select(null); changed(); viewAll();
  hud(`Původní Tokio: ${houses.size} domů + ${street.length} dílů ulice na původních místech. Můžeš ho měnit. (Ctrl+Z vrátí předchozí čtvrť.)`);
}
// "Václavské náměstí": a Prague-style boulevard built ONLY from what the builder has — original track pieces (a tram
// loop round the green middle strip), road / sidewalk / curb pieces cut from the original street, the original poles,
// bushes, benches, bikes, postboxes; the houses are custom houses (plaster + red tiles) with ORIGINAL windows and doors
// on the side facing the square, the National Museum at the top (green tiles). Stylised and shortened, not to scale.
function vaclavak(){
  if(playing) stopPlay();
  cancelTool(); const prevCity=cityInfo?.seed??null; clearCity();
  const objs=[...placedRoot.children], saved=tileList(), savedTracks=trackList();
  placedRoot.clear(); for(const t of saved) setTile(t[0],t[1],null);
  const P=Math.PI, X0=-319, X1=X0+5*TG.sx;                    // tram loop: track columns 0 and 5, rows -6…6
  withTrackBatch(()=>{
    for(const [x,z] of savedTracks) setTrack(x,z,false);
    for(let cz=-6;cz<=6;cz++){ setTrack(0,cz,true); setTrack(5,cz,true); }
    for(let cx=1;cx<=4;cx++){ setTrack(cx,-6,true); setTrack(cx,6,true); }
  });
  catenary=true;
  // street tiles (index ranges of the 40-grid): road between the outer sidewalks, a green island inside the loop
  const T=(x,z)=>tileAt(x+1,z+1);                             // tile whose min corner is (x,z)
  const [rx0,rz0]=T(-375,-950), [rx1,rz1]=T(265,450);          // road: x -375…305, z -950…490
  const [ix0,iz0]=T(-255,-710), [ix1,iz1]=T(145,170);          // island: x -255…185, z -710…210
  const [ox0]=T(-495,0), [ox1]=T(385,0), [,oz0]=T(0,-1070), [,oz1]=T(0,570);
  const kit=[]; const K=(id,ix,iz,r,y=0)=>{ const [x,z]=tileCenter(ix,iz); kit.push({asset:id,p:[x,y,z],r}); };
  for(let ix=ox0;ix<=ox1;ix++) for(let iz=oz0;iz<=oz1;iz++){
    const inRoad=ix>=rx0&&ix<=rx1&&iz>=rz0&&iz<=rz1, inIsland=ix>=ix0&&ix<=ix1&&iz>=iz0&&iz<=iz1;
    if(inIsland){
      const L=ix===ix0, R=ix===ix1, Tp=iz===iz0, Bt=iz===iz1;
      // curb pieces: canonical road on -z; corner: road on -z and +x (rotations: -π/2 → road +x, π → +z, π/2 → -x)
      if(Tp&&R) K('KIT_CORNER',ix,iz,0); else if(Bt&&R) K('KIT_CORNER',ix,iz,-P/2); else if(Bt&&L) K('KIT_CORNER',ix,iz,P); else if(Tp&&L) K('KIT_CORNER',ix,iz,P/2);
      else if(Tp) K('KIT_SIDEWALK_CURB',ix,iz,0); else if(R) K('KIT_SIDEWALK_CURB',ix,iz,-P/2); else if(Bt) K('KIT_SIDEWALK_CURB',ix,iz,P); else if(L) K('KIT_SIDEWALK_CURB',ix,iz,P/2);
      else setTile(ix,iz,'sidewalk');
    } else if(inRoad) setTile(ix,iz,'road');
    else if(iz>rz1 && ix>=rx0 && ix<=rx1) iz===rz1+1?K('KIT_SIDEWALK_CURB',ix,iz,0):setTile(ix,iz,'sidewalk');            // Můstek end
    else if(iz<rz0 && ix>=rx0 && ix<=rx1) iz===rz0-1?K('KIT_SIDEWALK_CURB',ix,iz,P):setTile(ix,iz,'sidewalk');          // museum end
    else if(ix<rx0 && iz>=rz0 && iz<=rz1) ix===rx0-1?K('KIT_SIDEWALK_CURB',ix,iz,-P/2):setTile(ix,iz,'sidewalk');       // left side
    else if(ix>rx1 && iz>=rz0 && iz<=rz1) ix===rx1+1?K('KIT_SIDEWALK_CURB',ix,iz,P/2):setTile(ix,iz,'sidewalk');        // right side
    else setTile(ix,iz,'sidewalk');
  }
  for(const it of kit) addItem(it);
  // houses: custom, edge to edge, their front (+z) facing the square; windows/doors are original parts on that front
  const colors=['#f3e3b8','#e8b77a','#d5e2c8','#f0c4b0','#fbf3e2','#c9d5e6','#ead2ad','#f4dca6'];
  const house=(c,x,z,r)=>{ const o=addItem({custom:{shape:'rect',wallTex:'plaster',roofTex:'redtile',roofColor:'#b4523a',roof:'gable',tintKeep:false,...c},p:[x,0,z],r}); o.updateMatrixWorld(true); facade(o,c); return o; };
  const onWall=(host,id,lx,ly,lz)=>{
    const a=assets.get(id); if(!a) return;
    const pt=host.localToWorld(new THREE.Vector3(lx,ly,lz)), n=new THREE.Vector3(0,0,1).transformDirection(host.matrixWorld);
    const rot=a.userData.facing?rotationToFace(a.userData.facing,[n.x,n.y,n.z]):0;
    const g=a.clone(); g.rotation.set(0,rot,0); g.updateMatrixWorld(true);
    const b=new THREE.Box3().setFromObject(g), cc=b.getCenter(new THREE.Vector3()), h=b.getSize(new THREE.Vector3()).multiplyScalar(.5);
    const obj=addItem({asset:id,p:surfacePlacement(cc.toArray(),h.toArray(),pt.toArray(),n.toArray()),r:rot}); hostUnder(obj,host);
  };
  const facade=(o,c)=>{
    const cols=Math.max(1,Math.floor((c.w-30)/62)), step=c.w/cols, front=c.d/2;
    for(let f=1;f<c.floors;f++) for(let i=0;i<cols;i++) onWall(o,c.tall&&f%2?'ASSET_1149':'ASSET_1133',-c.w/2+step*(i+0.5),f*FLOOR_H+FLOOR_H/2+2,front);
    onWall(o,'ASSET_275',0,42,front);                                                          // shop door on the ground floor
    if(c.w>150){ onWall(o,'ASSET_1149',-c.w/2+28,38,front); onWall(o,'ASSET_1149',c.w/2-28,38,front); }
  };
  const widths=[170,150,190,140,180,160,200,150,170];
  let n=0;
  for(const [side,x,r] of [[-1,-495-75,P/2],[1,425+75,-P/2]]){
    let z=-950;
    while(z<490){ const w=Math.min(widths[n%widths.length],490-z); if(w<60) break;
      house({w,d:150,floors:5+(n*7%3),color:colors[n%colors.length],tall:n%3===1},x,z+w/2,r); z+=w; n++; }
  }
  // the National Museum at the top of the square: long main building + taller middle with a green "dome"
  const mz=-1070-90;
  house({w:520,d:180,floors:5,color:'#e9dcc2',roofTex:'greentile',roofColor:'#6f9c84',roof:'gable'},-40,mz,0);
  house({w:150,d:150,floors:7,color:'#efe4cf',roofTex:'greentile',roofColor:'#6f9c84',roof:'pyramid',shape:'square'},-40,mz+20,0);
  // the green middle strip: original bushes, flower hedges, benches; people, bikes and postboxes on the pavements
  const put=(id,x,z,r=0,y=3.3)=>{ if(assets.has(id)) addItem({asset:id,p:[x,y,z],r}); };
  const mid=(-255+185)/2;
  for(let z=-660;z<=150;z+=110){ put('ASSET_653',mid-110,z); put('ASSET_653',mid+110,z); put('ASSET_395',mid,z+55,P/2); }
  for(const z of [-560,-240,80]) put('ASSET_706',mid,z);
  put('ASSET_049',mid+40,-300,P);
  for(const [x,z,id,r] of [[-440,-600,'COMBO_BIKE_1',0],[-440,-200,'ASSET_164',P/2],[-440,250,'COMBO_BIKE_2',0],[365,-450,'ASSET_164',-P/2],[365,100,'COMBO_BIKE_1',P],[-200,-1000,'ASSET_395',0],[120,-1000,'ASSET_395',0],[-100,540,'ASSET_653',0],[40,540,'ASSET_653',0]]) put(id,x,z,r);
  // two trams on the loop, in the middle of their cells, facing along the track
  const tram=tramAssetId(), set=trackSet(), fo=tramForward();
  if(tram) for(const [c,nb] of [[[0,0],[0,-1]],[[5,2],[5,3]]]){ const m=trackPath(c,null,nb,set).at(0); addItem({asset:tram,p:[m.x,0,m.z],r:m.heading+fo}); }
  refreshAllTracks();
  pushUndo({type:'clear',objs,tiles:saved,tracks:savedTracks,city:prevCity}); select(null); changed(); viewAll();
  hud('Václavské náměstí (Praha) z dílů: tramvajový okruh, zelený pás, domy s originálními okny, nahoře Národní muzeum. Stiskni ▶ PLAY. (Ctrl+Z vrátí předchozí čtvrť.)');
}
// "Nová čtvrť": empty lot. Undoable with Ctrl+Z, so one accidental click loses nothing.
function newDistrict(){
  if(playing) stopPlay();
  if(!placedRoot.children.length && !tiles.size && !tracks.size && !cityInfo) return hud('Čtvrť je už prázdná — začni vlevo domem.');
  cancelTool(); const prevCity=cityInfo?.seed??null; clearCity();
  const objs=[...placedRoot.children], saved=tileList(), savedTracks=trackList(); placedRoot.clear(); for(const t of saved) setTile(t[0],t[1],null); for(const [x,z] of savedTracks) setTrack(x,z,false);
  pushUndo({type:'clear',objs,tiles:saved,tracks:savedTracks,city:prevCity}); select(null); changed();
  hud('Nová prázdná čtvrť. (Ctrl+Z vrátí tu předchozí.) Vyber dům vlevo a klikni na zem.');
}

// ---------- input ----------
// Phones / tablets (finger = coarse pointer): texts speak about tapping and fingers, not the mouse and keys.
const TOUCH_UI=matchMedia('(pointer:coarse)').matches;
function touchText(t){
  return t.split('·').map(x=>x.trim()).filter(x=>!/^(Esc|R\/Q\/E|R =|R\/Q|pravé tlačítko|Shift|M =|D =|G =|F =|H =)/.test(x)).join(' · ')
    .replace(/klik = položit/g,'ťukni = náhled, ✓ = položit').replace(/kliknout|klikni/g,'ťukni').replace(/klik/g,'ťuknutí')
    .replace(/táhni myší|tahem myši|tahem levým tlačítkem/g,'táhni prstem').replace(/najeď myší \/ prstem|najeď myší|Najeď myší/g,'ťukni')
    .replace(/Ctrl\+Shift\+Z/g,'↷ Znovu').replace(/Ctrl\+Z/g,'↶ Zpět').replace(/míři na/g,'ťukni na').replace(/ vlevo/g,' dole');
}
function hud(t){ $('hud').textContent=TOUCH_UI?touchText(t):t; }
function initInput(){
  const el=renderer.domElement; let down=null;
  // Press on a placed object and drag = move it right away (works with a finger too); a short tap just selects it.
  let grab=null, dragMoving=false;
  el.addEventListener('pointermove',e=>{
    pointer(e);
    if(grab && !dragMoving && Math.hypot(e.clientX-grab.x,e.clientY-grab.y)>10){
      // start sliding the object exactly from where it was grabbed: it keeps its height and never jumps to the cursor
      const o=grab.item; select(o); o.updateMatrixWorld(true);
      grab.w0=o.getWorldPosition(new THREE.Vector3()); grab.before=itemOf(o); grab.parent=o.parent; dragMoving=!!grab.p0;
    }
    if(dragMoving && grab){
      const p=ray.ray.intersectPlane(grab.plane,new THREE.Vector3());
      if(p){ const o=grab.item, w=grab.w0.clone().add(p.sub(grab.p0)); o.position.copy(o.parent.worldToLocal(w)); }
      return;
    }
    if(e.pointerType==='touch' && tool && tool.kind!=='tile') return;   // finger: the preview moves only on a tap
    if(fingers.size>1) return;
    if(tool?.kind==='tile') paintAt(); else placeGhost();
  });
  el.addEventListener('pointerdown',e=>{
    fingers.add(e.pointerId);
    if(fingers.size>1){                               // second finger = zoom / move the view: stop painting or grabbing
      if(paintStroke){ if(paintStroke.length){ pushUndo({type:'tiles',changes:paintStroke}); changed(); } paintStroke=null; }
      if(grab&&!dragMoving){ grab=null; controls.enabled=true; }
      down=null; return;
    }
    if(playing) return;
    if(e.button===0 && tool?.kind==='tile'){ pointer(e); paintStroke=[]; paintStroke.last=null; paintStroke.problems=trackProblemKeys(); paintAt(); return; }
    if(e.button===0) down={x:e.clientX,y:e.clientY};
    if(e.button===0 && !tool){
      pointer(e); const targets=[]; placedRoot.traverse(o=>{ if(o.isMesh && !o.userData.isOutline) targets.push(o); });
      const hit=ray.intersectObjects(targets,false)[0];
      // finger: only the SELECTED thing can be dragged (tap first) — a drag elsewhere turns the view (a city is full of houses)
      if(hit && e.pointerType==='touch' && itemAt(hit.object)!==selected){ /* orbit */ }
      else if(hit){ const plane=new THREE.Plane(new THREE.Vector3(0,1,0),-hit.point.y); grab={x:e.clientX,y:e.clientY,item:itemAt(hit.object),plane,p0:hit.point.clone()}; controls.enabled=false; }   // p0 = exactly where it was grabbed   // no camera spin while grabbing
    }
  });
  window.addEventListener('pointerup',e=>{ fingers.delete(e.pointerId); });
  window.addEventListener('pointercancel',e=>{ fingers.delete(e.pointerId); });
  window.addEventListener('pointerup',e=>{
    if(paintStroke){
      const fresh=[...trackProblemKeys()].filter(k=>!paintStroke.problems.has(k));
      if(tool?.id==='track' && paintStroke.length && fresh.length){            // the original track has no junctions and no tighter bends: undo the stroke
        withTrackBatch(()=>{ for(const ch of [...paintStroke].reverse()){ if(ch.track) setTrack(ch.cx,ch.cz,ch.before); else setTile(ch.ix,ch.iz,ch.before); } });
        hud(fresh.some(k=>k.startsWith('junction'))?'✗ Koleje se nesmí křížit ani větvit – originál to neumí. Tah vrácen.':'✗ Zatáčka potřebuje aspoň 2 pole rovně před i za sebou (jako v originále). Tah vrácen.');
      } else if(paintStroke.length){ pushUndo({type:'tiles',changes:paintStroke}); changed(); }
      paintStroke=null;
    }
  });
  el.addEventListener('pointerup',e=>{
    controls.enabled=true;
    if(dragMoving && ORIGINAL_MODE && !snapObjectToTarget(grab.item)){   // not its spot: back where it was
      dragMoving=false; const o=grab.item, b=grab.before; grab.parent.add(o); o.position.set(...b.p); o.rotation.set(0,b.r,0); o.scale.set(b.m?-1:1,1,1);
      grab=null; down=null; hud('✗ Tam to nepatří — díl se vrátil na své místo.'); return;
    }
    if(dragMoving){ dragMoving=false; pushUndo({type:'move',obj:grab.item,before:grab.before,beforeParent:grab.parent}); changed(); grab=null; down=null; return; }
    if(grab){ const it=grab.item; grab=null; down=null; if(!tool){ select(it); return; } }
    if(tool?.kind==='tile' || playing) return;
    if(e.button!==0 || !down) return; const moved=Math.hypot(e.clientX-down.x,e.clientY-down.y)>(e.pointerType==='touch'?12:5);   // a finger always wobbles a bit down=null; if(moved) return;  // a drag orbits the camera
    pointer(e);
    if(tool && e.pointerType==='touch'){ placeGhost(); placeBar(tool.ghost.visible); return; }   // finger: preview first, ✓ puts it down
    if(tool){ placeGhost(); commitPlacement(); return; }
    const targets=[]; placedRoot.traverse(o=>{ if(o.isMesh && !o.userData.isOutline) targets.push(o); });
    const hit=ray.intersectObjects(targets,false)[0]; select(hit?itemAt(hit.object):null);
  });
  window.addEventListener('keydown',e=>{
    if(e.target.tagName==='INPUT'||e.target.tagName==='SELECT') return;
    const k=e.key.toLowerCase();
    if(k===' '){ e.preventDefault(); togglePlay(); return; }
    if(playing) return;
    if((e.ctrlKey||e.metaKey)&&k==='z'){ e.preventDefault(); if(e.shiftKey) redo(); else undo(); return; }
    if((e.ctrlKey||e.metaKey)&&k==='y'){ e.preventDefault(); redo(); return; }
    if(e.ctrlKey||e.metaKey) return;               // leave browser shortcuts (Cmd+R, Cmd+D…) alone
    if(k==='escape'){ if(tool) cancelTool(); else select(null); }
    if(selected && !tool && ['arrowleft','arrowright','arrowup','arrowdown','pageup','pagedown'].includes(k)){ e.preventDefault(); nudge(k,e.shiftKey?10:1); return; }
    if(k==='r') rotateBy(Math.PI/2);
    if(k==='m') mirrorToggle();
    if(k==='q') rotateBy(Math.PI/12);
    if(k==='e') rotateBy(-Math.PI/12);
    if(k==='g') moveSelected();
    if(k==='delete'||k==='backspace') deleteSelected();
    if(k==='d') duplicateSelected();
    if(k==='f') focusSelected();
    if(k==='h') viewAll();
  });
  // iPhone: after the keyboard closes Safari may leave the page shifted up (the top bar disappears) — put it back
  document.addEventListener('focusout',()=>setTimeout(()=>window.scrollTo(0,0),60));
  window.visualViewport?.addEventListener('resize',()=>{ if(!document.activeElement||document.activeElement===document.body) window.scrollTo(0,0); });
  $('pbOk').onclick=()=>{ if(!tool) return; commitPlacement(); if(tool&&tool.kind!=='tile') placeBar(false); };
  $('pbRot').onclick=()=>{ rotateBy(Math.PI/2); };
  $('pbEnd').onclick=()=>{ cancelTool(); };
  $('tabHouses').onclick=()=>{ paletteTab='houses'; renderPalette(); };
  $('tabParts').onclick=()=>{ paletteTab='parts'; renderPalette(); };
  $('rotBtn').onclick=()=>rotateBy(Math.PI/2);
  $('abMove').onclick=()=>moveSelected(); $('abCopy').onclick=()=>duplicateSelected(); $('abRot').onclick=()=>rotateBy(Math.PI/2);
  $('abMirror').onclick=()=>mirrorToggle(); $('abDel').onclick=()=>deleteSelected(); $('abFacade').onclick=showFacades; $('abClose').onclick=()=>select(null); $('mirrorBtn').onclick=mirrorToggle; $('moveBtn').onclick=moveSelected; $('delBtn').onclick=deleteSelected;
  $('undoBtn').onclick=undo; $('redoBtn').onclick=redo; $('saveBtn').onclick=saveFile; $('loadBtn').onclick=()=>$('loadFile').click(); $('newBtn').onclick=newDistrict; $('modeBtn').onclick=()=>{ location.href=ORIGINAL_MODE?'builder.html':'builder.html?mode=original'; }; $('originalBtn').onclick=originalTokyo; $('vaclavBtn').onclick=vaclavak; $('cityBtn').onclick=cityTokyo;
  $('dupBtn').onclick=duplicateSelected; $('focusBtn').onclick=focusSelected; $('viewAllBtn').onclick=viewAll;
  $('tabStreet').onclick=()=>{ paletteTab='street'; renderPalette(); };
  $('tabCustom').onclick=()=>{ paletteTab='custom'; renderPalette(); };
  $('helpBtn').onclick=()=>document.body.classList.toggle('help');
  $('playBtn').onclick=togglePlay;
  $('loadFile').onchange=e=>{ if(e.target.files[0]) loadFile(e.target.files[0]); e.target.value=''; };
}

// ---------- start ----------
init3D(); initInput();
loadEverything().then(()=>{
  $('loading').remove(); initFilters(); if(ORIGINAL_MODE) initOriginalMode(); renderPalette();
  let restored=0;
  try{
    const saved=JSON.parse(localStorage.getItem(AUTOSAVE_KEY)||'null');
    if(saved){
      // "Původní Tokio" from before 28. 10. was placed ~200 below the ground: lift such a saved city back up
      const low=Math.min(...saved.items.map(it=>it.p[1]));
      if(low<-100) for(const it of saved.items) it.p[1]-=low;
      applyLayout(saved); restored=saved.items.length;
    }
  }catch(e){ console.warn('autosave ignored',e); }
  changed();
  $('headStatus').textContent=`READY · ${houses.size} domů · ${assets.size} dílů`; $('headStatus').classList.add('ok');
  if(!ORIGINAL_MODE) hud(restored?`Obnoveno ${restored} položek z minula. Pro začátek od nuly: Nová čtvrť (nahoře).`:'Vyber dům vlevo (Holý / Celý) a klikni na zem.');
}).catch(e=>{ console.error(e); $('loading').innerHTML=`<div style="max-width:520px;text-align:center"><b>Builder nejde spustit</b><br>${e.message}</div>`; $('headStatus').textContent='CHYBA'; });
// ---------- MĚSTO TOKIO (Phase 2V) ----------
// A big city made ONLY of LittlestTokyo pieces: ~500 houses (the five original houses in their variants and facade
// colours, some stacked into towers), 30 tram loops (original track pieces, original poles and wires) with 2 trams
// each, streets and blocks cut from the original street, original parts scattered per district, the original
// LittlestTokyo in the middle. 30 districts, each with its own theme and its own random choices, so no two are alike.
// Thousands of copies of the same thing are drawn as InstancedMesh batches of one merged prototype (one draw call per
// material) — otherwise 500 houses (up to 1500 meshes each) would never run in a browser. The city is regenerated from
// its seed (layout.city); it is a backdrop: you build on top of it, its houses are not single items.
let cityRoot=null, cityInfo=null, cityTrams=[];
const cityProtos=new Map();
const CITY_SEED=20261030;

function cityRng(seed){ let a=seed>>>0; return ()=>{ a=(a+0x6D2B79F5)>>>0; let t=a; t=Math.imul(t^t>>>15,t|1); t^=t+Math.imul(t^t>>>7,t|61); return ((t^t>>>14)>>>0)/4294967296; }; }
const pick=(r,arr)=>arr[Math.floor(r()*arr.length)];
const pickW=(r,pairs)=>{ const tot=pairs.reduce((s,p)=>s+p[1],0); let x=r()*tot; for(const [v,w] of pairs){ if((x-=w)<0) return v; } return pairs[0][0]; };

// Object3D → its meshes merged per material (in the object's own frame) + its bounding box
function cityProto(key,build){
  if(cityProtos.has(key)) return cityProtos.get(key);
  const obj=build(); if(!obj){ cityProtos.set(key,null); return null; }
  obj.updateMatrixWorld(true);
  const inv=obj.matrixWorld.clone().invert(), groups=new Map(), v=new THREE.Vector3();
  obj.traverse(m=>{
    if(!m.isMesh) return;
    for(let p=m;p;p=p.parent) if(!p.visible) return;
    const M=new THREE.Matrix4().multiplyMatrices(inv,m.matrixWorld), N=new THREE.Matrix3().getNormalMatrix(M);
    const g=m.geometry.index?m.geometry.toNonIndexed():m.geometry, P=g.attributes.position, Nn=g.attributes.normal, U=g.attributes.uv;
    const mats=Array.isArray(m.material)?m.material:[m.material];
    const ranges=Array.isArray(m.material)&&g.groups.length?g.groups:[{start:0,count:P.count,materialIndex:0}];
    for(const rg of ranges){
      const mat=mats[rg.materialIndex]; if(!mat) continue;
      let e=groups.get(mat.uuid); if(!e) groups.set(mat.uuid,e={pos:[],nor:[],uv:[],mat,outline:!!m.userData.isOutline});
      for(let i=rg.start;i<rg.start+rg.count&&i<P.count;i++){
        v.fromBufferAttribute(P,i).applyMatrix4(M); e.pos.push(v.x,v.y,v.z);
        if(Nn){ v.fromBufferAttribute(Nn,i).applyMatrix3(N).normalize(); e.nor.push(v.x,v.y,v.z); } else e.nor.push(0,1,0);
        e.uv.push(U?U.getX(i):0,U?U.getY(i):0);
      }
    }
  });
  const parts=[...groups.values()].filter(e=>e.pos.length).map(e=>{
    const geo=new THREE.BufferGeometry();
    geo.setAttribute('position',new THREE.Float32BufferAttribute(e.pos,3)); geo.setAttribute('normal',new THREE.Float32BufferAttribute(e.nor,3)); geo.setAttribute('uv',new THREE.Float32BufferAttribute(e.uv,2));
    geo.computeBoundingSphere(); return {geo,mat:e.mat,outline:e.outline};
  });
  const pr={parts, box:new THREE.Box3().setFromObject(obj)};
  cityProtos.set(key,pr); return pr;
}
// collects copies (world matrices) per prototype, then makes one InstancedMesh per prototype material
function cityBatch(){
  const m=new Map(), M=new THREE.Matrix4(), q=new THREE.Quaternion(), Y=new THREE.Vector3(0,1,0);
  return {
    add(pr,x,y,z,ry=0,sx=1){ if(!pr) return; let e=m.get(pr); if(!e) m.set(pr,e=[]); q.setFromAxisAngle(Y,ry); e.push(M.compose(new THREE.Vector3(x,y,z),q,new THREE.Vector3(sx,1,1)).clone()); },
    build(root){ let calls=0; for(const [pr,mats] of m) for(const p of pr.parts){ const im=new THREE.InstancedMesh(p.geo,p.mat,mats.length); mats.forEach((mm,i)=>im.setMatrixAt(i,mm)); im.instanceMatrix.needsUpdate=true; im.frustumCulled=false; if(p.outline) im.userData.isOutline=true; root.add(im); calls++; } return calls; },
    count(pr){ return m.get(pr)?.length||0; },
  };
}
// rotated footprint of a box (rotation k·90°): returns min/max x,z offsets from the pivot
function rotBox(box,k){
  const pts=[[box.min.x,box.min.z],[box.max.x,box.min.z],[box.max.x,box.max.z],[box.min.x,box.max.z]].map(([x,z])=>{ const a=k*Math.PI/2, c=Math.cos(a), s=Math.sin(a); return [x*c+z*s, -x*s+z*c]; });
  return {x0:Math.min(...pts.map(p=>p[0])), x1:Math.max(...pts.map(p=>p[0])), z0:Math.min(...pts.map(p=>p[1])), z1:Math.max(...pts.map(p=>p[1]))};
}

// district themes: what houses (type, mode, colours), how dense, stacked or not, what lies around
const MAIN_HOUSES=['ROOF_TOWER','PINK_TOWER','GREEN_GLASS','CORRUGATED'];
const CITY_TINTS=['','#f3c9bd','#a8d8c8','#9fbfe0','#f2dc8c','#f4f0e6','#c9735c','#b9b9bd'];
const CITY_THEMES={
  dense:     {name:'Hustá ulička',     modes:[['full',5],['turnkey',3],['bare',1]], tints:2, gap:4,  stack:0.15, park:0,   parts:['COMBO_BIKE_1','COMBO_BIKE_2','ASSET_051','ASSET_055','ASSET_232','ASSET_164','ASSET_1148','ASSET_444','ASSET_1508'], partsN:26},
  towers:    {name:'Věžáky',           modes:[['turnkey',4],['full',2],['bare',2]], tints:3, gap:10, stack:0.8,  park:0,   parts:['ASSET_653','ASSET_395','COMBO_BIKE_1','ASSET_158','ASSET_1148'], partsN:16},
  park:      {name:'Park',             modes:[['full',2],['turnkey',2]],            tints:1, gap:14, stack:0.1,  park:1,   parts:['ASSET_653','ASSET_706','ASSET_372','ASSET_334','ASSET_395','ASSET_1191','ASSET_297','ASSET_240','ASSET_130'], partsN:44},
  market:    {name:'Tržiště',          modes:[['full',4],['turnkey',2]],            tints:2, gap:6,  stack:0.2,  park:0.5, plaza:['ASSET_518','ASSET_264','ASSET_1378','ASSET_121','ASSET_517','ASSET_232','ASSET_895','ASSET_807','ASSET_051','ASSET_243'], parts:['COMBO_BIKE_2','ASSET_164','ASSET_1508'], partsN:14},
  industrial:{name:'Sklady a dílny',   modes:[['raw',3],['bare',3],['turnkey',1]], tints:1, gap:12, stack:0.1,  park:0,   houses:[['CORRUGATED',5],['GREEN_GLASS',1],['ROOF_TOWER',1]], parts:['ASSET_264','ASSET_1378','ASSET_1056','ASSET_109','ASSET_1385','ASSET_1500','ASSET_1508','ASSET_243','ASSET_055'], partsN:30},
  colorful:  {name:'Barevná čtvrť',    modes:[['turnkey',4],['bare',2],['full',1]], tints:6, gap:6,  stack:0.3,  park:0,   parts:['ASSET_130','ASSET_240','COMBO_BIKE_1','ASSET_395','ASSET_653'], partsN:18},
  shopping:  {name:'Nákupní třída',    modes:[['full',6],['turnkey',1]],            tints:2, gap:3,  stack:0.25, park:0,   parts:['ASSET_1180','ASSET_993','ASSET_094','ASSET_232','ASSET_444','ASSET_051','COMBO_BIKE_2','ASSET_807'], partsN:24, landmark:'ASSET_1212'},
  quiet:     {name:'Tichá čtvrť',      modes:[['bare',3],['turnkey',2],['raw',1]],  tints:3, gap:16, stack:0,    park:0.3, parts:['ASSET_372','ASSET_334','ASSET_394','ASSET_719','ASSET_240','ASSET_130','ASSET_934'], partsN:26},
  lucky:     {name:'Čtvrť kočky štěstí',modes:[['full',3],['turnkey',3]],           tints:4, gap:8,  stack:0.35, park:0.6, parts:['ASSET_653','ASSET_706','ASSET_807','ASSET_395','COMBO_BIKE_1'], partsN:20, landmark:'ASSET_1499'},
};

function buildCity(seed){
  clearCity();
  const t0=performance.now(), rnd=cityRng(seed);
  cityRoot=new THREE.Group(); cityRoot.name='CITY'; scene.add(cityRoot);
  const B=cityBatch(), lift=originalLift(), SW=3.3;
  const P2=Math.PI/2, info={seed, houses:0, districts:[], loops:0, trams:0, parts:0};
  // ---- prototypes ----
  const houseProto=(name,mode,tint)=>cityProto(`H|${name}|${mode}|${tint}`,()=>houses.has(name)?makeHouse(name,mode,tint||null):null);
  const assetProto=id=>assets.has(id)?cityProto('A|'+id,()=>assets.get(id).clone()):null;
  const flat=g=>{ const c=g.clone(); c.children=c.children.filter(m=>!m.userData.isOutline); return c; };   // flat street tiles: no ink outline (it shows as lines from afar)
  const roadP=cityProto('T|road',()=>flat(slabCut('road'))), walkP=cityProto('T|walk',()=>flat(slabCut('sidewalk')));
  const curbP=assetProto('KIT_SIDEWALK_CURB'), cornerP=assetProto('KIT_CORNER');
  const strX=cityProto('S|x',()=>straightPiece(TG.sx)), strZ=cityProto('S|z',()=>straightPiece(TG.sz));
  const cornerProto=(a,b)=>cityProto(`C|${a.toFixed(2)}|${b.toFixed(2)}`,()=>cornerPiece(a,b));
  poleKit();
  const poleP=poleModel?cityProto('POLE',()=>poleModel.clone()):null;
  const wireP=wireModels?cityProto('WIRES',()=>{ const g=new THREE.Group(); for(const w of wireModels){ const c=w.model.clone(); c.position.z=w.attach[1]; g.add(c); } return g; }):null;
  // ---- the district grid: 6 × 5 districts of 14 × 14 track cells; the middle one holds the original LittlestTokyo ----
  const COLS=6, ROWS=5, DC=14, MID=[2,2], FIT=0.8;   // FIT: houses may overlap a little (wires, balconies), like in the original
  const cellMin=c=>cellCenter(c).map((v,i)=>v-(i?TG.sz:TG.sx)/2);
  const tileEdgeUp=(v,o)=>o+Math.ceil((v-o)/TILE)*TILE, tileEdgeDown=(v,o)=>o+Math.floor((v-o)/TILE)*TILE;
  const blocks=[];             // {x0,x1,z0,z1, theme, kind:'houses'|'park'|'plaza'}
  const SLAB={x0:-355,x1:185,z0:-300,z1:250};
  const themeKeys=Object.keys(CITY_THEMES);
  // deal themes so neighbours differ: a shuffled cycle through all themes
  const order=[]; while(order.length<COLS*ROWS){ const s=[...themeKeys].sort(()=>rnd()-0.5); order.push(...s); }
  const loops=[];
  for(let j=0;j<ROWS;j++) for(let i=0;i<COLS;i++){
    const co=[(i-MID[0])*DC-1,(j-MID[1])*DC-1], isMid=i===MID[0]&&j===MID[1];
    const [dx0,dz0]=cellMin(co), dx1=dx0+DC*TG.sx, dz1=dz0+DC*TG.sz;
    const theme=isMid?'original':order[j*COLS+i], th=CITY_THEMES[theme];
    // the tram loop: a rectangle of track cells (5–7 × 5–7), placed differently in every district
    const W=isMid?7:5+Math.floor(rnd()*3), H=isMid?7:5+Math.floor(rnd()*3);
    const a0=co[0]+1+(isMid?0:Math.floor(rnd()*(12-W))), b0=co[1]+1+(isMid?0:Math.floor(rnd()*(12-H)));
    const cells=[]; for(let x=a0;x<=a0+W;x++) cells.push([x,b0]); for(let z=b0+1;z<=b0+H;z++) cells.push([a0+W,z]);
    for(let x=a0+W-1;x>=a0;x--) cells.push([x,b0+H]); for(let z=b0+H-1;z>b0;z--) cells.push([a0,z]);
    const set=new Set(cells.map(c=>c.join(',')));
    const onSlab=c=>isMid && ((c[1]===0&&c[0]>=0&&c[0]<=4)||(c[0]===0&&c[1]>=0&&c[1]<=4));   // drawn by the original slab itself
    loops.push({cells,set,onSlab});
    const [Lx0,Lz0]=cellCenter([a0,b0]), [Lx1,Lz1]=cellCenter([a0+W,b0+H]);
    info.districts.push({i,j,theme:isMid?'Původní Tokio':th.name});
    // blocks: the island inside the loop + strips between the loop and the district edge (streets 80 wide between)
    const snap=(x0,x1,z0,z1)=>({x0:tileEdgeUp(x0,TILE_OX),x1:tileEdgeDown(x1,TILE_OX),z0:tileEdgeUp(z0,TILE_OZ),z1:tileEdgeDown(z1,TILE_OZ)});
    const okB=b=>b.x1-b.x0>=120&&b.z1-b.z0>=120;
    const addB=(b,kind)=>{ if(okB(b)) blocks.push({...b,theme,kind,mid:isMid}); };
    const IN=125, OUT=100, E=40;
    if(isMid){
      addB(snap(SLAB.x1+40,Lx1-IN,Lz0+IN,Lz1-IN),'houses'); addB(snap(Lx0+IN,SLAB.x1,SLAB.z1+40,Lz1-IN),'houses');
    } else {
      const island=snap(Lx0+IN,Lx1-IN,Lz0+IN,Lz1-IN);
      addB(island, rnd()<(th.park||0)?(th.plaza?'plaza':'park'):'houses');
    }
    const strips=[[dx0+E,dx1-E,dz0+E,Lz0-OUT],[dx0+E,dx1-E,Lz1+OUT,dz1-E],[dx0+E,Lx0-OUT,Lz0-OUT+80,Lz1+OUT-80],[Lx1+OUT,dx1-E,Lz0-OUT+80,Lz1+OUT-80]];
    for(const [x0,x1,z0,z1] of strips){
      // long strips are cut into blocks with streets between them
      const horiz=x1-x0>z1-z0, len=horiz?x1-x0:z1-z0; let s=horiz?x0:z0;
      while(len>0 && s<(horiz?x1:z1)-120){
        const L=Math.min(240+Math.floor(rnd()*7)*40,(horiz?x1:z1)-s);
        const b=horiz?snap(s,s+L,z0,z1):snap(x0,x1,s,s+L);
        addB(b, theme!=='original'&&rnd()<(th?.park||0)*0.35?'park':'houses');
        s+=L+80;
      }
    }
  }
  // ---- ground: original asphalt everywhere (not under the original slab), blocks of original paving with curbs ----
  const all=info.districts.length, [gx0,gz0]=cellMin([-MID[0]*DC-1,-MID[1]*DC-1]), gx1=gx0+COLS*DC*TG.sx, gz1=gz0+ROWS*DC*TG.sz;
  const [ti0,tk0]=tileAt(gx0+1,gz0+1), [ti1,tk1]=tileAt(gx1-1,gz1-1);
  for(let ix=ti0;ix<=ti1;ix++) for(let iz=tk0;iz<=tk1;iz++){
    const [x,z]=tileCenter(ix,iz); if(x+20>SLAB.x0&&x-20<SLAB.x1&&z+20>SLAB.z0&&z-20<SLAB.z1) continue;
    B.add(roadP,x,0,z);
  }
  for(const b of blocks){
    const [i0,k0]=tileAt(b.x0+1,b.z0+1), [i1,k1]=tileAt(b.x1-1,b.z1-1);
    for(let ix=i0;ix<=i1;ix++) for(let iz=k0;iz<=k1;iz++){
      const [x,z]=tileCenter(ix,iz), L=ix===i0, R=ix===i1, T=iz===k0, Bt=iz===k1;
      if(T&&R) B.add(cornerP,x,0,z,0); else if(Bt&&R) B.add(cornerP,x,0,z,-P2); else if(Bt&&L) B.add(cornerP,x,0,z,Math.PI); else if(T&&L) B.add(cornerP,x,0,z,P2);
      else if(T) B.add(curbP,x,0,z,0); else if(R) B.add(curbP,x,0,z,-P2); else if(Bt) B.add(curbP,x,0,z,Math.PI); else if(L) B.add(curbP,x,0,z,P2);
      else B.add(walkP,x,0,z);
    }
  }
  // ---- the original LittlestTokyo in the middle district (merged, without its tram: the city trams drive there) ----
  const origP=cityProto('ORIGINAL',()=>{
    const g=new THREE.Group();
    for(const name of houses.keys()){ const p=housePivot(name), h=makeHouse(name,'full'); h.position.set(p.x,p.y+lift,p.z); g.add(h); }
    for(const n of assets.values()){ const u=n.userData; if(u.house!=='STREET'||u.kit||u.whole==='TRAM'||comboMembers.has(n.name)) continue; const c=n.clone(); c.position.set(u.origin[0],u.origin[1]+lift,u.origin[2]); g.add(c); }
    return g;
  });
  B.add(origP,0,0,0);
  // ---- tracks, poles and wires of all 30 loops ----
  for(const lp of loops){
    const corners=trackCorners(lp.set);
    for(const c of lp.cells){
      if(lp.onSlab(c)) continue;
      const [x,z]=cellCenter(c), role=corners.roles.get(c.join(','));
      if(role){ if(role.role==='bend') B.add(cornerProto(armLen(role.dA),armLen(role.dB)),x,0,z,Math.atan2(-role.dA[1],role.dA[0])); continue; }
      const alongX=lp.set.has(`${c[0]-1},${c[1]}`)||lp.set.has(`${c[0]+1},${c[1]}`);
      B.add(alongX?strX:strZ,x,0,z,alongX?0:P2);
    }
    // poles: the original pole at every corner (and its mirror), on straights every 3rd cell; wires pole to pole
    const poles=[];
    lp.cells.forEach((c,idx)=>{
      const k=c.join(','), role=corners.roles.get(k), [x,z]=cellCenter(c);
      if(role){ if(role.role!=='bend') return;
        const {dA,dB}=role, at=(a,b)=>[x+dA[0]*a+dB[0]*b, z+dA[1]*a+dB[1]*b], pa=POLE_BASE[0]-TG.x0, pb=POLE_BASE[1]-TG.z0;
        poles.push({idx:idx-0.5,p:at(pa,pb),dir:dA}); poles.push({idx:idx+0.5,p:at(pb,pa),dir:dB}); return; }
      if(lp.onSlab(c)) return;
      const alongX=lp.set.has(`${c[0]-1},${c[1]}`)||lp.set.has(`${c[0]+1},${c[1]}`);
      if((alongX?c[0]:c[1])%3!==0) return;
      poles.push({idx,p:alongX?[x,z-POLE_SIDE]:[x-POLE_SIDE,z],dir:alongX?[1,0]:[0,1]});
    });
    poles.sort((a,b)=>a.idx-b.idx);
    for(const pl of poles) B.add(poleP,pl.p[0],0,pl.p[1],Math.atan2(-pl.dir[1],pl.dir[0]));
    for(let i=0;i<poles.length;i++){
      const a0=poles[i].p, b0=poles[(i+1)%poles.length].p, L0=Math.hypot(b0[0]-a0[0],b0[1]-a0[1]); if(L0<WIRE_ARM+WIRE_BACK+5) continue;
      const u=[(b0[0]-a0[0])/L0,(b0[1]-a0[1])/L0], a=[a0[0]+u[0]*WIRE_ARM,a0[1]+u[1]*WIRE_ARM], L=L0-WIRE_ARM-WIRE_BACK;
      B.add(wireP,a[0],0,a[1],Math.atan2(-u[1],u[0]),L);
    }
    info.loops++;
  }
  // ---- houses, parks, plazas and parts ----
  const placeOn=(pr,x,z,y,ry)=>{ if(!pr) return; const c=pr.box.getCenter(new THREE.Vector3()), s=Math.sin(ry), co=Math.cos(ry); B.add(pr,x-(c.x*co+c.z*s),y-pr.box.min.y,z-(-c.x*s+c.z*co),ry); info.parts++; };
  for(const b of blocks){
    if(b.theme==='original') b.theme='dense';
    const th=CITY_THEMES[b.theme], r=cityRng((seed^(b.x0*73856093)^(b.z0*19349663))>>>0);
    const tints=b.mid?['']:[''].concat([...CITY_TINTS].slice(1).sort(()=>r()-0.5).slice(0,th.tints));
    const scatter=(ids,n,edgeOnly)=>{ for(let k=0;k<n;k++){ const id=pick(r,ids); const pr=assetProto(id); if(!pr) continue;
      let x,z; if(edgeOnly){ const side=Math.floor(r()*4), t=r(); x=side<2?b.x0+14+t*(b.x1-b.x0-28):(side===2?b.x0+14:b.x1-14); z=side<2?(side?b.z1-14:b.z0+14):b.z0+14+t*(b.z1-b.z0-28); }
      else { x=b.x0+25+r()*(b.x1-b.x0-50); z=b.z0+25+r()*(b.z1-b.z0-50); }
      placeOn(pr,x,z,SW,Math.floor(r()*4)*P2); } };
    if(b.kind==='park'){
      const ids=['ASSET_653','ASSET_706','ASSET_372','ASSET_334','ASSET_394','ASSET_719','ASSET_395','ASSET_1191','ASSET_240'];
      for(let x=b.x0+40;x<b.x1-30;x+=70+Math.floor(r()*3)*15) for(let z=b.z0+40;z<b.z1-30;z+=70+Math.floor(r()*3)*15) if(r()<0.8) placeOn(assetProto(pick(r,ids)),x,z,SW,Math.floor(r()*4)*P2);
      if(th.landmark) placeOn(assetProto(th.landmark),(b.x0+b.x1)/2,(b.z0+b.z1)/2,SW,Math.floor(r()*4)*P2);
      continue;
    }
    if(b.kind==='plaza'){
      for(let x=b.x0+45;x<b.x1-40;x+=80) for(let z=b.z0+45;z<b.z1-40;z+=70) if(r()<0.75) placeOn(assetProto(pick(r,th.plaza)),x+(r()-0.5)*20,z+(r()-0.5)*20,SW,Math.floor(r()*4)*P2);
      continue;
    }
    // houses: rows packed along the block (shelf packing), random type / variant / turn, some stacked into towers
    const typeW=th.houses||MAIN_HOUSES.map(h=>[h,1]);
    let z=b.z0+8, rowD=0, x=b.x0+8, misses=0;
    while(misses<10){
      const name=pickW(r,typeW), mode=pickW(r,th.modes), tint=pick(r,tints), k=Math.floor(r()*4);
      const pr=houseProto(name,mode,mode==='raw'?'':tint); if(!pr){ misses++; continue; }
      const f=rotBox(pr.box,k), w=(f.x1-f.x0)*FIT, d=(f.z1-f.z0)*FIT;
      if(x+w>b.x1-8){ if(x===b.x0+8){ misses++; continue; } x=b.x0+8; z+=rowD+th.gap; rowD=0; }
      if(z+d>b.z1-8){ misses++; x=b.x0+8; continue; }
      const px=x+w/2-(f.x0+f.x1)/2, pz=z+d/2-(f.z0+f.z1)/2;
      B.add(pr,px,SW,pz,k*P2); info.houses++;
      // stacked: another house on its roof (or the gable tower that tops a house in the original)
      const roofOf=n=>houseProto(n,'raw')?.box.max.y??0;      // the bare structure's roof (antennas and signs stick out above it)
      let top=SW+roofOf(name), levels=0;
      while(r()<th.stack && levels<2){
        const up=r()<0.4?'GABLE_TOWER':pick(r,MAIN_HOUSES), upP=houseProto(up,pickW(r,th.modes)==='full'&&levels===0?'full':'turnkey',pick(r,tints));
        if(!upP) break; const k2=Math.floor(r()*4), f2=rotBox(upP.box,k2);
        const cx=px+(f.x0+f.x1)/2, cz=pz+(f.z0+f.z1)/2;
        B.add(upP,cx-(f2.x0+f2.x1)/2,top-upP.box.min.y,cz-(f2.z0+f2.z1)/2,k2*P2); info.houses++;
        top+=roofOf(up)-upP.box.min.y; levels++;
      }
      x+=w+th.gap; rowD=Math.max(rowD,d);
    }
    scatter(th.parts,Math.round(th.partsN*(b.x1-b.x0)*(b.z1-b.z0)/250000)+2,true);
  }
  info.drawCalls=B.build(cityRoot);
  // ---- 60 trams: two on every loop, half a loop apart; merged per material, moved by cityTick ----
  const tramId=tramAssetId(), tramP=tramId?cityProto('TRAM',()=>assets.get(tramId).clone()):null, fo=tramForward();
  if(tramP) for(const lp of loops) for(const h of [0,0.5]){
    const i=Math.floor(h*lp.cells.length)+1, cur=lp.cells[i%lp.cells.length], next=lp.cells[(i+1)%lp.cells.length];
    const g=new THREE.Group(); for(const p of tramP.parts){ const m=new THREE.Mesh(p.geo,p.mat); if(p.outline) m.userData.isOutline=true; g.add(m); }
    const tr={obj:g,set:lp.set,start:{cur,next},cur,prev:null,next,path:trackPath(cur,null,next,lp.set),d:0,fo};
    const m=tr.path.at(0); g.position.set(m.x,0,m.z); g.rotation.y=m.heading+fo; cityRoot.add(g); cityTrams.push(tr); info.trams++;
  }
  info.ms=Math.round(performance.now()-t0);
  cityInfo=info; console.log('MĚSTO TOKIO',info);
  return info;
}
function clearCity(){
  if(cityRoot){ scene.remove(cityRoot); cityRoot.traverse(o=>{ if(o.isInstancedMesh) o.dispose?.(); }); }
  cityRoot=null; cityInfo=null; cityTrams=[];
}
function setCity(seed){ if(seed) buildCity(seed); else clearCity(); }
function cityPlayStart(){ for(const t of cityTrams){ t.cur=t.start.cur; t.next=t.start.next; t.prev=null; t.d=0; t.path=trackPath(t.cur,null,t.next,t.set); } }
function cityTick(dt){
  for(const tr of cityTrams){
    tr.d+=dt*TRAM_SPEED;
    while(tr.d>=tr.path.length){ tr.d-=tr.path.length; const after=trackStep(tr.set,tr.cur,tr.next)||tr.cur; tr.prev=tr.cur; tr.cur=tr.next; tr.next=after; tr.path=trackPath(tr.cur,tr.prev,tr.next,tr.set); }
    const p=tr.path.at(tr.d); tr.obj.position.x=p.x; tr.obj.position.z=p.z; tr.obj.rotation.y=p.heading+tr.fo;
  }
}
function cityPlayStop(){ cityPlayStart(); for(const t of cityTrams){ const m=t.path.at(0); t.obj.position.set(m.x,0,m.z); t.obj.rotation.y=m.heading+t.fo; } }
// the "Město Tokio" button: replaces the scene with the city (Ctrl+Z brings the previous scene back)
function cityTokyo(){
  if(playing) stopPlay();
  cancelTool();
  const prevCity=cityInfo?.seed??null, objs=[...placedRoot.children], saved=tileList(), savedTracks=trackList();
  placedRoot.clear(); for(const t of saved) setTile(t[0],t[1],null); withTrackBatch(()=>{ for(const [x,z] of savedTracks) setTrack(x,z,false); });
  hud('Stavím Město Tokio… (chvilku to trvá)');
  setTimeout(()=>{
    const info=buildCity(CITY_SEED);
    pushUndo({type:'clear',objs,tiles:saved,tracks:savedTracks,city:prevCity}); select(null); changed();
    frame(new THREE.Box3().setFromObject(cityRoot));
    hud(`🌆 Město Tokio: ${info.houses} domů, ${info.loops} tramvajových tratí, ${info.trams} tramvají, ${info.districts.length} čtvrtí (každá jiná), uprostřed Původní Tokio. Stiskni ▶ PLAY. (Ctrl+Z vrátí předchozí čtvrť.)`);
  },30);
}

window.__builder={vaclavak, cityTokyo, buildCity, get cityInfo(){return cityInfo}, get cityTrams(){return cityTrams}, get cityRoot(){return cityRoot}, get designs(){return designs}, get targets(){return targets}, mirrorToggle, makeCustomHouse, get customParams(){return customParams}, applyCustomToSelected, redo, originalTokyo, tracks, setTrack, footprintOf, togglePlay, tick,  get playing(){return playing}, get trams(){return trams}, animatedSrc, get placed(){return placedRoot}, get tool(){return tool}, assets, houses, startTool, commitPlacement, applyLayout, layout, undo, select, get selected(){return selected}, scene:()=>scene, camera:()=>camera, controls:()=>controls};
})();
