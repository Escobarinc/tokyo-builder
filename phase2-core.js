(function(global){
  'use strict';

  const CATEGORIES = [
    'unassigned','shell','window','door','shopfront','balcony','railing','awning','sign',
    'light','ac','pipe','roofprop','plant','road','decal','stairs','whole_object','ignore'
  ];

  const WHOLE_RX = /(tram|train|car|vehicle|bike|bicycle|scooter|vending|bench|trash|bin|hydrant|mailbox)/i;
  const RULES = [
    ['window', /(window|mado|glass|glassmat|pane)/i],
    ['door', /(door|entrance|gate)/i],
    ['shopfront', /(shop|store|front|display)/i],
    ['balcony', /(balcony|balc)/i],
    ['railing', /(rail|railing|fence)/i],
    ['awning', /(awning|canopy|sunshade)/i],
    ['sign', /(sign|billboard|advert|neon|logo)/i],
    ['light', /(lamp|light|lantern)/i],
    ['ac', /(^|[_\-. ])(ac|aircon|air_condition)/i],
    ['pipe', /(pipe|duct|gutter|drain|wire|cable)/i],
    ['roofprop', /(antenna|chimney|vent|roof|tank)/i],
    ['plant', /(plant|flower|pot|tree|bush|shrub|leaf|leaves|foliage)/i],
    ['road', /(road|street|track|railway|sidewalk|pavement|crosswalk)/i],
  ];

  function classifyName(name){
    const n = String(name || '');
    if (WHOLE_RX.test(n)) return 'whole_object';
    for (const [category, rx] of RULES) if (rx.test(n)) return category;
    return 'unassigned';
  }

  function clamp01(v){ return Math.max(0, Math.min(1, Number(v)||0)); }
  function suggestPartCategory(meta={}){
    const name = [meta.name,meta.sourceName,meta.materialName].filter(Boolean).join(' ');
    const direct = classifyName(name);
    if (direct !== 'unassigned') return {category:direct, confidence:0.98, reason:'name/material match'};

    const size = Array.isArray(meta.size) ? meta.size.map(v=>Math.max(0,Number(v)||0)) : [0,0,0];
    const b = Array.isArray(meta.buildingSize) ? meta.buildingSize.map(v=>Math.max(1e-9,Number(v)||0)) : [1,1,1];
    const rx=size[0]/b[0], ry=size[1]/b[1], rz=size[2]/b[2];
    const maxr=Math.max(rx,ry,rz), minDim=Math.max(1e-9,Math.min(...size)), maxDim=Math.max(...size,1e-9);
    const thin=minDim/maxDim < 0.12;
    const y=clamp01(meta.centerYNorm ?? 0.5);
    const tris=Math.max(0,Number(meta.triangles)||0);

    if ((rx>0.42 || rz>0.42) && ry>0.18) return {category:'shell',confidence:0.90,reason:'large structural component'};
    if (ry>0.48 && (rx>0.18 || rz>0.18)) return {category:'shell',confidence:0.86,reason:'tall structural component'};
    if (tris>1200 && maxr>0.28) return {category:'shell',confidence:0.84,reason:'large high-detail component'};
    if (thin && y>0.12 && y<0.92 && maxr<0.34 && ry>0.06) return {category:'sign',confidence:0.68,reason:'thin facade-sized component'};
        if (y<0.25 && ry>0.08 && ry<0.42 && maxr<0.38) return {category:'shopfront',confidence:0.55,reason:'ground-floor facade component'};
    return {category:'unassigned',confidence:0,reason:'needs manual review'};
  }

  function quantize(v, eps){ return Math.round(v / eps); }

  function connectedTriangleComponents(positions, indices, epsilon=1e-5){
    if (!positions || positions.length % 3 !== 0) throw new Error('positions must be xyz triples');
    const vertexCount = positions.length / 3;
    const idx = indices ? Array.from(indices) : Array.from({length:vertexCount}, (_,i)=>i);
    if (idx.length % 3 !== 0) throw new Error('indices length must be divisible by 3');
    const triCount = idx.length / 3;
    const parent = new Int32Array(triCount);
    const rank = new Uint8Array(triCount);
    for(let i=0;i<triCount;i++) parent[i]=i;
    const find = (x)=>{ while(parent[x]!==x){ parent[x]=parent[parent[x]]; x=parent[x]; } return x; };
    const union = (a,b)=>{ a=find(a); b=find(b); if(a===b)return; if(rank[a]<rank[b]) [a,b]=[b,a]; parent[b]=a; if(rank[a]===rank[b])rank[a]++; };
    const firstByVertex = new Map();
    const vertexKey = (vi)=>{
      const o=vi*3;
      return `${quantize(positions[o],epsilon)},${quantize(positions[o+1],epsilon)},${quantize(positions[o+2],epsilon)}`;
    };
    for(let t=0;t<triCount;t++){
      for(let c=0;c<3;c++){
        const vi = idx[t*3+c];
        if (vi < 0 || vi >= vertexCount) throw new Error('index out of range');
        const key = vertexKey(vi);
        if(firstByVertex.has(key)) union(t, firstByVertex.get(key));
        else firstByVertex.set(key,t);
      }
    }
    const groups = new Map();
    for(let t=0;t<triCount;t++){
      const r=find(t);
      if(!groups.has(r)) groups.set(r,[]);
      groups.get(r).push(t);
    }
    return Array.from(groups.values()).sort((a,b)=>b.length-a.length);
  }

  function transformPoint(x,y,z,m){
    if(!m) return [x,y,z];
    const e=m;
    const w=e[3]*x+e[7]*y+e[11]*z+e[15] || 1;
    return [
      (e[0]*x+e[4]*y+e[8]*z+e[12])/w,
      (e[1]*x+e[5]*y+e[9]*z+e[13])/w,
      (e[2]*x+e[6]*y+e[10]*z+e[14])/w
    ];
  }

  function trianglesInAABB(positions, indices, box, matrixElements=null){
    if(!positions || positions.length%3!==0) throw new Error('positions must be xyz triples');
    if(!box || box.length!==6) throw new Error('box must be [minx,miny,minz,maxx,maxy,maxz]');
    const vertexCount=positions.length/3;
    const idx=indices?Array.from(indices):Array.from({length:vertexCount},(_,i)=>i);
    if(idx.length%3!==0) throw new Error('indices length must be divisible by 3');
    const out=[];
    const [minx,miny,minz,maxx,maxy,maxz]=box;
    for(let t=0;t<idx.length/3;t++){
      let cx=0,cy=0,cz=0;
      for(let c=0;c<3;c++){
        const vi=idx[t*3+c];
        if(vi<0||vi>=vertexCount) throw new Error('index out of range');
        const o=vi*3;
        const p=transformPoint(positions[o],positions[o+1],positions[o+2],matrixElements);
        cx+=p[0];cy+=p[1];cz+=p[2];
      }
      cx/=3;cy/=3;cz/=3;
      if(cx>=minx&&cx<=maxx&&cy>=miny&&cy<=maxy&&cz>=minz&&cz<=maxz) out.push(t);
    }
    return out;
  }

  class AssetRegistry {
    constructor(){ this.records = new Map(); this.buildingRootId = null; }
    upsert(id, data={}){
      let merged=this.records.get(id);
      if(!merged){ merged={id, category:'unassigned', visible:true, suggestion:'unassigned', confidence:0}; this.records.set(id,merged); }
      Object.assign(merged,data);
      if(!CATEGORIES.includes(merged.category)) merged.category='unassigned';
      if(!CATEGORIES.includes(merged.suggestion)) merged.suggestion='unassigned';
      return merged;
    }
    tag(id, category){
      if(!CATEGORIES.includes(category)) throw new Error(`Unknown category ${category}`);
      const rec=this.upsert(id); rec.category=category; return rec;
    }
    suggest(id, suggestion, confidence=0, reason=''){
      if(!CATEGORIES.includes(suggestion)) suggestion='unassigned';
      const rec=this.upsert(id); rec.suggestion=suggestion; rec.confidence=clamp01(confidence); rec.suggestionReason=reason; return rec;
    }
    setBuildingRoot(id){ this.buildingRootId=id; return id; }
    clear(){this.records.clear();this.buildingRootId=null;}
    counts(){
      const out={}; for(const c of CATEGORIES) out[c]=0;
      for(const r of this.records.values()) out[r.category]=(out[r.category]||0)+1;
      return out;
    }
    export(){ return {version:4, buildingRootId:this.buildingRootId, counts:this.counts(), assets:Array.from(this.records.values())}; }
  }

  // ---- Logical asset grouping (Phase 2I) ----
  // One real object is split across material meshes (glass/frame/paint/outline) and sometimes into
  // many tiny same-material pieces (leaves). Raw components → logical assets via three conservative edges:
  //   layer   : different source mesh, similar size (diag ratio ≤ layerRatio AND ≥ 2 of 3 axes within layerAxisRatio),
  //             the smaller box ≥ layerIn inside the overlap — a tall thin pole must not glue onto a whole building
  //   cluster : tiny pieces (≤ tinyTris, diag ≤ tinyDiag) of the same source mesh whose boxes touch (gap ≤ tinyGap)
  //   outline : every outline component joins the non-outline component with the best box IoU (≥ outlineIou)
  // standaloneMaterials: cables run across walls and grime decals sit on them — they never layer-merge with another material.
  // wholeSources: objects that stay ONE asset no matter how many pieces they are cut into (LittlestTokyo.glb mesh
  // names): the tram body + its two bogies, each tree (hundreds of leaf cards), the little character.
  const WHOLE_SOURCES = [
    ['TRAM', /^Object(675|680|681)_/],
    ['TREE_1', /^Object619_/], ['TREE_2', /^Object620_/], ['TREE_3', /^Object621_/], ['TREE_ROW', /^Object622_/],
    ['CHARACTER', /^(body|hand1|hand2|foot1|foot2|leaf)_/],
  ];
  const GROUP_DEFAULTS = {wholeSources:WHOLE_SOURCES, standaloneMaterials:['Material_5516','Material_5512'], pad:0.5, layerRatio:2, layerAxisRatio:2.5, layerIn:0.8, tinyTris:12, tinyDiag:8, tinyGap:0.3, outlineIou:0.3};
  function isOutlineComponent(c){ return /outline/i.test(`${c.material||''} ${c.source||''} ${c.name||''}`); }
  function boxDiag(c){ let s=0; for(let k=0;k<3;k++){ const e=c.max[k]-c.min[k]; s+=e*e; } return Math.sqrt(s); }
  function boxOverlap(A,B,pad){
    let inter=1, va=1, vb=1;
    for(let k=0;k<3;k++){
      const lo=Math.max(A.min[k],B.min[k]), hi=Math.min(A.max[k],B.max[k]);
      if(hi<lo-pad) return {iou:0, inSmall:0};
      inter*=Math.max(hi-lo,0)+pad; va*=A.max[k]-A.min[k]+pad; vb*=B.max[k]-B.min[k]+pad;
    }
    return {iou:inter/(va+vb-inter), inSmall:inter/Math.min(va,vb)};
  }
  function comparableAxes(A,B,ratio,pad){ let n=0; for(let k=0;k<3;k++){ const ea=A.max[k]-A.min[k], eb=B.max[k]-B.min[k]; if(Math.min(ea,eb)<2*pad){ n++; continue; } /* a flat plane's thickness axis never disqualifies */ if(Math.max(ea,eb)+pad<=ratio*(Math.min(ea,eb)+pad)) n++; } return n; }
  function boxGap(A,B){ let g=0; for(let k=0;k<3;k++) g=Math.max(g, A.min[k]-B.max[k], B.min[k]-A.max[k]); return g; }

  function groupLogicalAssets(components, options={}){
    const o={...GROUP_DEFAULTS, ...options};
    const n=components.length, parent=Array.from({length:n},(_,i)=>i), edges={whole:0, layer:0, cluster:0, outline:0};
    const find=x=>{ while(parent[x]!==x){ parent[x]=parent[parent[x]]; x=parent[x]; } return x; };
    const union=(a,b,kind)=>{ edges[kind]++; a=find(a); b=find(b); if(a!==b) parent[Math.max(a,b)]=Math.min(a,b); };
    const base=[], outlines=[], D=components.map(boxDiag);
    // whole objects first: every piece of one whole source joins one asset and takes part in no other edge
    const wholeOf=components.map(c=>{ const w=(o.wholeSources||[]).find(([,rx])=>rx.test(c.source||'')); return w?w[0]:null; });
    const firstOfWhole=new Map();
    components.forEach((c,i)=>{ const w=wholeOf[i]; if(!w) return; if(firstOfWhole.has(w)) union(firstOfWhole.get(w),i,'whole'); else firstOfWhole.set(w,i); });
    components.forEach((c,i)=>{ if(wholeOf[i]) return; (isOutlineComponent(c)?outlines:base).push(i); });
    for(let x=0;x<base.length;x++) for(let y=x+1;y<base.length;y++){
      const i=base[x], j=base[y], A=components[i], B=components[j];
      if(A.source===B.source){
        if((A.tris||0)<=o.tinyTris && (B.tris||0)<=o.tinyTris && D[i]<=o.tinyDiag && D[j]<=o.tinyDiag && boxGap(A,B)<=o.tinyGap) union(i,j,'cluster');
        continue;
      }
      if(o.standaloneMaterials.includes(A.material) || o.standaloneMaterials.includes(B.material)) continue;
      if(Math.max(D[i],D[j]) > o.layerRatio*Math.max(Math.min(D[i],D[j]),1e-9)) continue;
      if(comparableAxes(A,B,o.layerAxisRatio,o.pad)<2) continue;
      if(boxOverlap(A,B,o.pad).inSmall>=o.layerIn) union(i,j,'layer');
    }
    const orphanOutlines=[];
    for(const i of outlines){
      let best=0, bj=-1;
      for(const j of base){ const v=boxOverlap(components[i],components[j],o.pad).iou; if(v>best){ best=v; bj=j; } }
      if(bj>=0 && best>=o.outlineIou) union(bj,i,'outline'); else orphanOutlines.push(i);
    }
    const byRoot=new Map();
    for(let i=0;i<n;i++){ const r=find(i); if(!byRoot.has(r)) byRoot.set(r,[]); byRoot.get(r).push(i); }
    const groups=Array.from(byRoot.values()).map(members=>{
      const min=[Infinity,Infinity,Infinity], max=[-Infinity,-Infinity,-Infinity];
      for(const i of members) for(let k=0;k<3;k++){ min[k]=Math.min(min[k],components[i].min[k]); max[k]=Math.max(max[k],components[i].max[k]); }
      const layers=members.filter(i=>!isOutlineComponent(components[i]));
      const whole=wholeOf[members[0]]||null;
      return {
        members, min, max, whole,
        triangles:members.reduce((a,i)=>a+(components[i].tris||0),0),
        materials:Array.from(new Set(layers.map(i=>components[i].material))).sort(),
        layerCount:layers.length, outlineCount:members.length-layers.length,
        outlineOnly:layers.length===0,
      };
    });
    // Stable order (bottom→top, then x, then z) so IDs do not depend on mesh traversal order.
    const key=g=>[g.min[1],g.min[0],g.min[2]].map(v=>Math.round(v*1000));
    groups.sort((a,b)=>{ const ka=key(a), kb=key(b); return ka[0]-kb[0]||ka[1]-kb[1]||ka[2]-kb[2]; });
    groups.forEach((g,i)=>{ g.id=`ASSET_${String(i+1).padStart(3,'0')}`; });
    return {groups, edges, orphanOutlines, options:o};
  }

  // Asset-level category from material family + shape. Material families of LittlestTokyo.glb:
  // Material_5516 = alpha atlas shared by cables, bamboo/leaf cards and cracks (shape decides, low confidence),
  // Material_5511 = cardboard boxes, Material_5512 = grime/shadow decals,
  // interiors/alpha_glass/glass_transp = shop windows, alpha = antennas. 'normal' is a shared texture atlas → shape only.
  function classifyAsset(asset, components, buildingDiag){
    const mats=asset.materials, only=set=>mats.length>0 && mats.every(m=>set.includes(m)), has=m=>mats.includes(m);
    const ext=[0,1,2].map(k=>asset.max[k]-asset.min[k]).sort((a,b)=>b-a), diag=Math.hypot(...ext);
    const layers=asset.members.filter(i=>!isOutlineComponent(components[i]));
    if(asset.outlineOnly) return {category:'unassigned', confidence:0, reason:'outline without body'};
    if(has('Material_5511')) return {category:'whole_object', confidence:0.9, reason:'cardboard box material'};
    if(only(['Material_5512'])) return {category:'decal', confidence:0.85, reason:'grime/shadow decal material'};
    if(has('interiors')) return {category:'shopfront', confidence:0.85, reason:'interior-mapped shop window'};
    if(has('alpha_glass')||has('glass_transp')||has('glassmat')) return {category:'window', confidence:0.75, reason:'glass material'};
    if(only(['alpha'])) return {category:'roofprop', confidence:0.8, reason:'antenna alpha material'};
    if(layers.length>=20 && layers.every(i=>(components[i].tris||0)<=12)) return {category:'plant', confidence:0.9, reason:'cluster of tiny leaf pieces'};
    if(buildingDiag && ext[0]>=0.35*buildingDiag && ext[1]>=0.2*buildingDiag) return {category:'shell', confidence:0.8, reason:'large structural volume'};
    if(ext[0]>=6*Math.max(ext[1],1e-6)) return {category:'pipe', confidence:0.55, reason:'elongated (pole/pipe/cable/bamboo?)'};
    if(only(['Material_5516'])) return {category:'plant', confidence:0.5, reason:'alpha atlas card (leaf/crack?)'};
    if(only(['Plastic_Soft','metalmat']) && has('Plastic_Soft') && has('metalmat') && ext[0]<=3*ext[2] && diag>20 && diag<50) return {category:'ac', confidence:0.7, reason:'boxy plastic + metal grill'};
    return {category:'unassigned', confidence:0, reason:'needs visual review'};
  }
  // Stable key of an asset across runs: name of its heaviest member (ties → alphabetical).
  function assetKey(asset, components){
    let best=null;
    for(const i of asset.members){ const c=components[i]; if(!best || (c.tris||0)>(best.tris||0) || ((c.tris||0)===(best.tris||0) && c.name<best.name)) best=c; }
    return best?best.name:'';
  }

  // ---- Phase 2J: portable assets + 1:1 rebuild check ----
  // Where a builder may snap an asset. Structure stands on the ground; facade details hang on walls.
  const ATTACH_BY_CATEGORY = {
    shell:'ground', road:'ground', whole_object:'ground', plant:'ground', stairs:'ground',
    window:'wall', door:'wall', shopfront:'wall', balcony:'wall', railing:'wall', awning:'wall', sign:'wall',
    light:'wall', ac:'wall', pipe:'wall', decal:'wall', roofprop:'roof', ignore:'none', unassigned:'none',
  };
  function attachTypeFor(category){ return ATTACH_BY_CATEGORY[category] || 'none'; }
  // Pivot = bottom centre of the asset box, so an asset placed at y=0 stands on the ground.
  function assetPivot(min,max){ return [(min[0]+max[0])/2, min[1], (min[2]+max[2])/2]; }
  // Compare two RGBA pixel buffers of equal size. Background pixels (same in both) are not counted as covered.
  // tolerancePx>0 (needs width): a pixel only counts as differing when no pixel within that radius in the other image
  // matches it — 1-px-wide lines (cables, outlines) may land one pixel over after float rounding, that is not a defect.
  function pixelDiff(a,b,{threshold=24, background=null, width=0, tolerancePx=0}={}){
    if(a.length!==b.length) throw new Error('pixel buffers differ in size');
    if(tolerancePx>0 && !(width>0)) throw new Error('tolerancePx needs width');
    const height=width?a.length/4/width:0;
    const delta=(x,i,y,j)=>Math.max(Math.abs(x[i]-y[j]),Math.abs(x[i+1]-y[j+1]),Math.abs(x[i+2]-y[j+2]));
    const matchesNear=(x,y,i)=>{
      const p=i/4, px=p%width, py=(p-px)/width;
      for(let dy=-tolerancePx;dy<=tolerancePx;dy++) for(let dx=-tolerancePx;dx<=tolerancePx;dx++){
        const qx=px+dx, qy=py+dy; if(qx<0||qy<0||qx>=width||qy>=height) continue;
        if(delta(x,i,y,(qy*width+qx)*4)<=threshold) return true;
      }
      return false;
    };
    let differing=0, covered=0, maxDelta=0;
    for(let i=0;i<a.length;i+=4){
      const d=delta(a,i,b,i);
      const isBg=background && [0,1,2].every(k=>Math.abs(a[i+k]-background[k])<=2 && Math.abs(b[i+k]-background[k])<=2);
      if(!isBg) covered++;
      if(d<=threshold) continue;
      if(tolerancePx>0 && matchesNear(a,b,i) && matchesNear(b,a,i)) continue;
      differing++; if(d>maxDelta) maxDelta=d;
    }
    return {differing, covered, ratio:covered?differing/covered:0, maxDelta};
  }

  // ---- Phase 2K: split the extract into houses ----
  // Seeds = big volumetric shell assets (one main body per house). Other shell parts join the house they touch,
  // chained (roof tile → rooftop shed wall → main body). Shell parts touching no house form a fragment house
  // (usually a building cut by the crop box). Every non-shell asset goes to the house whose shell surface is nearest;
  // assets far from every house (tram, street props) belong to the street.
  // Distances use sampled surface points (asset.points = flat xyz array) when given — bounding boxes of big bodies
  // (stilts, decks) overlap their neighbours. Without points the box gap is used.
  // Houses in the diorama touch each other, so proximity alone mis-assigns shell parts (8/26 on Building A).
  // options.reviewed = {shell:{assetKey:houseName}, fragments:[houseName]} fixes shell membership; automation then only
  // places shell parts missing from the review and all non-shell assets.
  const HOUSE_DEFAULTS = {seedDiag:0.4, seedFlatness:0.3, attachGap:3, detailGap:12, groundBand:6};
  function boxExtents(a){ return [0,1,2].map(k=>a.max[k]-a.min[k]); }
  class PointGrid {
    constructor(cell){ this.cell=cell; this.map=new Map(); }
    key(x,y,z){ return `${Math.floor(x/this.cell)},${Math.floor(y/this.cell)},${Math.floor(z/this.cell)}`; }
    add(pts){ for(let i=0;i<pts.length;i+=3){ const k=this.key(pts[i],pts[i+1],pts[i+2]); let b=this.map.get(k); if(!b){ b=[]; this.map.set(k,b); } b.push(pts[i],pts[i+1],pts[i+2]); } return this; }
    // How many of pts lie within `cell` of the grid — the contact area between two touching parts.
    contact(pts){
      let n=0;
      for(let i=0;i<pts.length;i+=3){
        const x=pts[i], y=pts[i+1], z=pts[i+2], cx=Math.floor(x/this.cell), cy=Math.floor(y/this.cell), cz=Math.floor(z/this.cell);
        search: for(let dx=-1;dx<=1;dx++) for(let dy=-1;dy<=1;dy++) for(let dz=-1;dz<=1;dz++){
          const b=this.map.get(`${cx+dx},${cy+dy},${cz+dz}`); if(!b) continue;
          for(let j=0;j<b.length;j+=3) if(Math.hypot(b[j]-x,b[j+1]-y,b[j+2]-z)<=this.cell){ n++; break search; }
        }
      }
      return n;
    }
    // Smallest distance from any of pts to the grid (only exact up to `cell`; beyond that returns Infinity).
    nearest(pts){
      let best=Infinity;
      for(let i=0;i<pts.length;i+=3){
        const x=pts[i], y=pts[i+1], z=pts[i+2], cx=Math.floor(x/this.cell), cy=Math.floor(y/this.cell), cz=Math.floor(z/this.cell);
        for(let dx=-1;dx<=1;dx++) for(let dy=-1;dy<=1;dy++) for(let dz=-1;dz<=1;dz++){
          const b=this.map.get(`${cx+dx},${cy+dy},${cz+dz}`); if(!b) continue;
          for(let j=0;j<b.length;j+=3){ const d=Math.hypot(b[j]-x,b[j+1]-y,b[j+2]-z); if(d<best){ best=d; if(best===0) return 0; } }
        }
      }
      return best<=this.cell?best:Infinity;
    }
  }
  function segmentHouses(assets, options={}){
    const o={...HOUSE_DEFAULTS, ...options};
    const hasPoints=a=>Array.isArray(a.points) && a.points.length>0;
    const shells=assets.filter(a=>a.category==='shell');
    const maxDiag=Math.max(0,...shells.map(boxDiag));
    const isSeed=a=>{ const e=boxExtents(a).sort((x,y)=>y-x); return boxDiag(a)>=o.seedDiag*maxDiag && e[2]>=o.seedFlatness*e[0]; };
    const gridCache=new Map();
    const grid=(a,cell)=>{ const k=a.id+'@'+cell; if(!gridCache.has(k)) gridCache.set(k,new PointGrid(cell).add(a.points)); return gridCache.get(k); };
    // distance between two assets, exact up to `limit`, Infinity beyond
    const dist=(a,b,limit)=>{
      if(boxGap(a,b)>limit) return Infinity;
      if(!hasPoints(a)||!hasPoints(b)) return Math.max(0,boxGap(a,b)); // e.g. outline-only assets
      return grid(b,limit).nearest(a.points);
    };
    const houseOf=new Map(), houses=[];
    const reviewed=o.reviewed?.shell||{};
    for(const a of shells){
      const name=reviewed[a.key]; if(!name) continue;
      let h=houses.find(x=>x.name===name);
      if(!h){ h={name, seed:a.id, shell:[], details:[], incomplete:(o.reviewed.fragments||[]).includes(name), source:'review'}; houses.push(h); }
      h.shell.push(a); houseOf.set(a,h);
    }
    if(!houses.length) shells.filter(isSeed).sort((a,b)=>boxDiag(b)-boxDiag(a)).forEach(a=>{ const h={seed:a.id, shell:[a], details:[], incomplete:false}; houses.push(h); houseOf.set(a,h); });
    // contact area of a with house h (points of a within attachGap of h's shell); box overlap without points
    const contact=(a,h)=>h.shell.reduce((s,b)=>{
      if(boxGap(a,b)>o.attachGap) return s;
      if(!hasPoints(a)||!hasPoints(b)) return s+1;
      return s+grid(b,o.attachGap).contact(a.points);
    },0);
    let pending=shells.filter(a=>!houseOf.has(a));
    for(;;){
      let best=null;
      for(const a of pending) for(const h of houses){ const c=contact(a,h); if(c>0 && (!best||c>best.c)) best={a,h,c}; }
      if(!best) break;
      best.h.shell.push(best.a); houseOf.set(best.a,best.h); pending=pending.filter(x=>x!==best.a);
    }
    // Small loose shell pieces (sills, rails) join the nearest house within detailGap; only what is far from every
    // house becomes a fragment house.
    for(const a of [...pending]){
      let best=null;
      for(const h of houses){ const g=Math.min(...h.shell.map(b=>dist(a,b,o.detailGap))); if(g<=o.detailGap && (!best||g<best.g)) best={h,g}; }
      if(best){ best.h.shell.push(a); houseOf.set(a,best.h); pending=pending.filter(x=>x!==a); }
    }
    while(pending.length){
      const h={seed:pending[0].id, shell:[pending[0]], details:[], incomplete:true}; houses.push(h); houseOf.set(pending[0],h);
      pending=pending.slice(1);
      let grew=true;
      while(grew){ grew=false; for(const a of [...pending]) if(h.shell.some(b=>dist(a,b,o.attachGap)<=o.attachGap)){ h.shell.push(a); houseOf.set(a,h); pending=pending.filter(x=>x!==a); grew=true; } }
    }
    let loose=[];
    for(const a of assets){
      if(a.category==='shell') continue;
      if(a.street){ loose.push(a); continue; }       // ground slab, tram, trees… never belong to one house
      let best=null;
      for(const h of houses){ const g=Math.min(...h.shell.map(b=>dist(a,b,o.detailGap))); if(!best||g<best.g) best={h,g}; }
      if(best && best.g<=o.detailGap) best.h.details.push(a); else loose.push(a);
    }
    // Chain: a sign on a bracket on a pole fixed to a wall belongs to that house. Loose assets touching (≤ attachGap)
    // details of a house join the house with the largest contact; repeat until nothing changes. The rest is street.
    const contactCache=new Map();
    const touch=(a,b)=>{
      const k=a.id+'|'+b.id; if(contactCache.has(k)) return contactCache.get(k);
      const c=boxGap(a,b)>o.attachGap?0:(!hasPoints(a)||!hasPoints(b))?1:grid(b,o.attachGap).contact(a.points);
      contactCache.set(k,c); return c;
    };
    for(;;){
      let best=null;
      // only elevated things chain (a sign on a bracket); crates and cones on the street must not hop from one to
      // the next across the whole block
      for(const a of loose) if(!a.street) for(const h of houses){
        const foot=Math.min(...h.shell.map(b=>b.min[1]));
        if(a.min[1]<=foot+o.groundBand) continue;
        const c=h.details.reduce((s,b)=>s+touch(a,b),0);
        if(c>0 && (!best||c>best.c)) best={a,h,c};
      }
      if(!best) break;
      best.h.details.push(best.a); best.a.chained=true; loose=loose.filter(x=>x!==best.a);
    }
    const street=loose;
    houses.forEach((h,i)=>{ h.id=`HOUSE_${String(i+1).padStart(2,'0')}`; if(!h.name) h.name=h.id; if(!h.source) h.source='auto'; });
    return {houses, street, options:o, usedPoints:assets.filter(hasPoints).length};
  }

  // ---- Phase 2L: builder placement ----
  // Put an object flush onto a surface: its bounding box touches the surface at `hit` along `normal` and is centred
  // on `hit` in the other directions. boxCenter/half = world box of the object while its position is (0,0,0).
  function surfacePlacement(boxCenter, half, hit, normal){
    const n=normal.map(v=>v/(Math.hypot(...normal)||1));
    const reach=Math.abs(n[0])*half[0]+Math.abs(n[1])*half[1]+Math.abs(n[2])*half[2];
    return [0,1,2].map(k=>hit[k]+n[k]*reach-boxCenter[k]);
  }
  // Which way a detail faces: horizontal direction from the nearest point of its house's shell to the asset centre.
  // Returns [x,z] unit vector, or null when the asset is not beside a wall (e.g. on a roof: nearest point below it).
  function facingFromWall(center, wallPoints){
    let best=Infinity, bx=0, by=0, bz=0;
    for(let i=0;i<wallPoints.length;i+=3){
      const d=(wallPoints[i]-center[0])**2+(wallPoints[i+1]-center[1])**2+(wallPoints[i+2]-center[2])**2;
      if(d<best){ best=d; bx=wallPoints[i]; by=wallPoints[i+1]; bz=wallPoints[i+2]; }
    }
    if(!Number.isFinite(best)) return null;
    const v=[center[0]-bx, center[1]-by, center[2]-bz], h=Math.hypot(v[0],v[2]);
    if(h<1e-6 || h<Math.abs(v[1])) return null;
    return [v[0]/h, v[2]/h];
  }
  // Better facing for flat details (signs, posters): the front is along the asset's own thinnest horizontal axis,
  // pointing away from the wall that lies BEHIND it along that axis. A poster in a corner is perpendicular to the
  // nearest wall, so the nearest-wall direction alone is 90° off there. Bulky assets (AC units) fall back to it.
  function facingForAsset(assetPoints, wallPoints, {flatness=0.35}={}){
    const n=assetPoints.length/3; if(!n) return null;
    let cx=0,cy=0,cz=0; for(let i=0;i<assetPoints.length;i+=3){ cx+=assetPoints[i]; cy+=assetPoints[i+1]; cz+=assetPoints[i+2]; }
    cx/=n; cy/=n; cz/=n;
    let sxx=0,sxz=0,szz=0, hy=0;
    for(let i=0;i<assetPoints.length;i+=3){ const dx=assetPoints[i]-cx, dz=assetPoints[i+2]-cz; sxx+=dx*dx; sxz+=dx*dz; szz+=dz*dz; hy=Math.max(hy,Math.abs(assetPoints[i+1]-cy)); }
    const tr=sxx+szz, det=sxx*szz-sxz*sxz, disc=Math.sqrt(Math.max(tr*tr/4-det,0)), lmax=tr/2+disc, lmin=tr/2-disc;
    if(lmax<=1e-9) return facingFromWall([cx,cy,cz],wallPoints);
    if(Math.sqrt(Math.max(lmin,0)/lmax)>=flatness) return facingFromWall([cx,cy,cz],wallPoints);
    // minor eigenvector of [[sxx,sxz],[sxz,szz]]
    let ax=sxz, az=lmin-sxx; if(Math.hypot(ax,az)<1e-9){ ax=lmin-szz; az=sxz; } if(Math.hypot(ax,az)<1e-9){ ax=1; az=0; }
    const len=Math.hypot(ax,az); ax/=len; az/=len;
    const halfWidth=Math.sqrt(lmax/n)*1.8+1, reachY=hy+2;
    const behind=sgn=>{ let best=Infinity;
      for(let i=0;i<wallPoints.length;i+=3){
        const dx=wallPoints[i]-cx, dy=wallPoints[i+1]-cy, dz=wallPoints[i+2]-cz, d=(dx*ax+dz*az)*sgn;
        if(d<=0) continue;
        const lx=dx-sgn*d*ax, lz=dz-sgn*d*az;
        if(Math.hypot(lx,lz)<=halfWidth && Math.abs(dy)<=reachY && d<best) best=d;
      }
      return best; };
    const tPlus=behind(1), tMinus=behind(-1);
    if(!Number.isFinite(tPlus) && !Number.isFinite(tMinus)){
      // Nothing directly behind (hangs on a rail, behind glass…): keep the flat side out, pick the side facing away
      // from the nearest wall so it is at least never shown edge-on.
      const away=facingFromWall([cx,cy,cz],wallPoints);
      return (away && away[0]*ax+away[1]*az<0) ? [-ax,-az] : [ax,az];
    }
    return tPlus<tMinus ? [-ax,-az] : [ax,az];      // the wall is behind → front points the other way
  }
  // Rotation about Y that turns an asset whose front points along `facing` (at rotation 0) to look along `normal`.
  function rotationToFace(facing, normal){ return Math.atan2(normal[0],normal[2]) - Math.atan2(facing[0],facing[1]); }
  // House-to-house snapping on the ground (footprints = {minX,maxX,minZ,maxZ} of the house SHELL, signs excluded).
  // Per axis the smallest shift within `tol` that makes walls touch (edge to edge, only when the other axis overlaps)
  // or lines fronts up (equal edges). A result that would push houses into each other is dropped axis by axis.
  // A footprint dropped INTO another house is first pushed out the shortest way (houses never interpenetrate).
  function snapFootprint(moving, others, tol){
    const area0=(a,b)=>Math.max(0,Math.min(a.maxX,b.maxX)-Math.max(a.minX,b.minX))*Math.max(0,Math.min(a.maxZ,b.maxZ)-Math.max(a.minZ,b.minZ));
    if(others.some(o=>area0(moving,o)>1e-6)){
      const pushes=[];
      for(const o of others) if(area0(moving,o)>1e-6) pushes.push([o.maxX-moving.minX,0,o],[o.minX-moving.maxX,0,o],[0,o.maxZ-moving.minZ,o],[0,o.minZ-moving.maxZ,o]);
      pushes.sort((a,b)=>Math.abs(a[0]+a[1])-Math.abs(b[0]+b[1]));
      for(const [dx,dz,o] of pushes){
        const m={minX:moving.minX+dx,maxX:moving.maxX+dx,minZ:moving.minZ+dz,maxZ:moving.maxZ+dz};
        if(others.every(x=>area0(m,x)<=1e-6)){
          const r=snapFootprint(m,others,tol);            // then align the front along the wall it now touches
          const push={d:dx||dz,kind:'push',to:o};
          return {dx:dx+r.dx,dz:dz+r.dz,snapX:dx?push:r.snapX,snapZ:dz?push:r.snapZ};
        }
      }
      return {dx:0,dz:0,snapX:null,snapZ:null,blocked:true};
    }
    const overlap1=(a0,a1,b0,b1,m=0)=>Math.min(a1,b1)-Math.max(a0,b0)>m;
    const area=(a,b)=>Math.max(0,Math.min(a.maxX,b.maxX)-Math.max(a.minX,b.minX))*Math.max(0,Math.min(a.maxZ,b.maxZ)-Math.max(a.minZ,b.minZ));
    const best=(cands)=>cands.filter(c=>Math.abs(c.d)<=tol).sort((x,y)=>Math.abs(x.d)-Math.abs(y.d)||(x.kind==='touch'?-1:1))[0]||null;
    const cx=[], cz=[];
    for(const o of others){
      if(overlap1(moving.minZ,moving.maxZ,o.minZ-tol,o.maxZ+tol)){
        cx.push({d:o.maxX-moving.minX,kind:'touch',to:o}, {d:o.minX-moving.maxX,kind:'touch',to:o});
      }
      if(overlap1(moving.minX,moving.maxX,o.minX-tol,o.maxX+tol)){
        cz.push({d:o.maxZ-moving.minZ,kind:'touch',to:o}, {d:o.minZ-moving.maxZ,kind:'touch',to:o});
      }
      cx.push({d:o.minX-moving.minX,kind:'align',to:o}, {d:o.maxX-moving.maxX,kind:'align',to:o});
      cz.push({d:o.minZ-moving.minZ,kind:'align',to:o}, {d:o.maxZ-moving.maxZ,kind:'align',to:o});
    }
    const sx=best(cx), sz=best(cz);
    const shifted=(dx,dz)=>({minX:moving.minX+dx,maxX:moving.maxX+dx,minZ:moving.minZ+dz,maxZ:moving.maxZ+dz});
    const free=(dx,dz)=>others.every(o=>area(shifted(dx,dz),o)<=1e-6);
    for(const [x,z] of [[sx,sz],[sx,null],[null,sz]]){
      const dx=x?x.d:0, dz=z?z.d:0;
      if((x||z) && free(dx,dz)) return {dx,dz,snapX:x,snapZ:z};
    }
    return {dx:0,dz:0,snapX:null,snapZ:null};
  }
  const TILE_TYPES=['road','sidewalk','track'];
  // Tram routing on track tiles (4-neighbour grid). From `cur`, coming from `prev`: go straight if possible,
  // otherwise turn (left before right, so routes are deterministic), at a dead end turn back.
  const DIRS=[[1,0],[0,1],[-1,0],[0,-1]];
  function trackNeighbours(tracks, [x,z]){ return DIRS.map(([dx,dz])=>[x+dx,z+dz]).filter(([a,b])=>tracks.has(`${a},${b}`)); }
  function trackStep(tracks, prev, cur){
    const nb=trackNeighbours(tracks,cur);
    if(!nb.length) return null;
    if(!prev) return nb[0];
    const dir=[cur[0]-prev[0],cur[1]-prev[1]];
    const straight=[cur[0]+dir[0],cur[1]+dir[1]], left=[cur[0]-dir[1],cur[1]+dir[0]], right=[cur[0]+dir[1],cur[1]-dir[0]];
    for(const c of [straight,left,right]) if(tracks.has(`${c[0]},${c[1]}`)) return c;
    return prev;                                     // dead end → back the way it came
  }
  // Track grid of the ORIGINAL tram line (Phase 2T). In LittlestTokyo the line runs along x at z=-246 and along z at
  // x=-319 and leaves the street slab at x=183 / z=249, 4.5 cells from the corner, so cells are centred on those
  // lines and end exactly at the slab edge: drawn track continues the original one without a step.
  const TRACK_GRID={x0:-319, z0:-246, sx:502/4.5, sz:495/4.5};
  const cellCenter=([cx,cz],G=TRACK_GRID)=>[G.x0+cx*G.sx, G.z0+cz*G.sz];
  const cellAt=(x,z,G=TRACK_GRID)=>[Math.round((x-G.x0)/G.sx), Math.round((z-G.z0)/G.sz)];
  // The original corner (local frame: corner point at 0, arm A along +a, arm B along +b): straight to 225.5, a 45° arc
  // of radius 111, a diagonal, a 45° arc, straight again. A drawn corner is that curve with its arms 2.5 cells long,
  // so it covers the bend cell and two cells of each arm.
  const CORNER={turn:225.5, r:111.06};
  function cornerCurve(armA, armB){
    const {turn:T,r:R}=CORNER, k=Math.SQRT1_2, pts=[[armA,0],[T,0]];
    for(let i=1;i<=12;i++){ const t=Math.PI/4*i/12; pts.push([T-R*Math.sin(t), R-R*Math.cos(t)]); }      // first arc, centre (T,R)
    for(let i=0;i<=12;i++){ const t=Math.PI/4*(1-i/12); pts.push([R-R*Math.cos(t), T-R*Math.sin(t)]); }  // second arc, centre (R,T)
    pts.push([0,armB]);
    return pts.filter((p,i)=>!i||Math.hypot(p[0]-pts[i-1][0],p[1]-pts[i-1][1])>1e-6);
  }
  const key=c=>`${c[0]},${c[1]}`, add=(a,b,f=1)=>[a[0]+b[0]*f,a[1]+b[1]*f];
  // Which cells belong to a corner. A bend (two perpendicular neighbours) is valid when both arms run straight for
  // two cells that no other bend or junction uses. Returns roles per cell and the problems (junctions, short arms).
  function trackCorners(tracks){
    const roles=new Map(), problems=[], has=c=>tracks.has(key(c));
    const nbDirs=c=>DIRS.filter(d=>has(add(c,d)));
    const straightAlong=(c,d)=>has(c) && nbDirs(c).every(e=>e[0]===d[0]&&e[1]===d[1]||e[0]===-d[0]&&e[1]===-d[1]);
    for(const k of tracks.keys()){
      const c=k.split(',').map(Number), ds=nbDirs(c);
      if(ds.length>2){ problems.push({cell:c,why:'junction'}); continue; }
      if(ds.length!==2 || ds[0][0]===-ds[1][0]&&ds[0][1]===-ds[1][1]) continue;
      let [dA,dB]=ds; if(dA[0]*dB[1]-dA[1]*dB[0]!==1) [dA,dB]=[dB,dA];          // A→B turns like +x→+z (a rotation, never a mirror)
      const arms=[add(c,dA),add(c,dA,2),add(c,dB),add(c,dB,2)];
      if(!arms.every((a,i)=>straightAlong(a,i<2?dA:dB))){ problems.push({cell:c,why:'short'}); continue; }
      const corner={bend:c,dA,dB};
      [['A2',arms[1]],['A1',arms[0]],['bend',c],['B1',arms[2]],['B2',arms[3]]].forEach(([role,cell])=>{
        if(roles.has(key(cell))) problems.push({cell,why:'overlap'}); else roles.set(key(cell),{...corner,role});
      });
    }
    return {roles,problems};
  }
  function polyPath(pts){
    const cum=[0]; for(let i=1;i<pts.length;i++) cum.push(cum[i-1]+Math.hypot(pts[i][0]-pts[i-1][0],pts[i][1]-pts[i-1][1]));
    const L=cum[cum.length-1];
    return {length:L, pts, at:d=>{
      d=Math.min(Math.max(d,0),L); let i=1; while(i<pts.length-1 && cum[i]<d) i++;
      const a=pts[i-1], b=pts[i], seg=cum[i]-cum[i-1], u=seg?(d-cum[i-1])/seg:0;
      return {x:a[0]+(b[0]-a[0])*u, z:a[1]+(b[1]-a[1])*u, heading:Math.atan2(b[0]-a[0],b[1]-a[1])};
    }};
  }
  // points of polyline `pts` between distances d0 and d1
  function subPath(pts,d0,d1){ const P=polyPath(pts), out=[], cum=[0];
    for(let i=1;i<pts.length;i++) cum.push(cum[i-1]+Math.hypot(pts[i][0]-pts[i-1][0],pts[i][1]-pts[i-1][1]));
    const p0=P.at(d0); out.push([p0.x,p0.z]); for(let i=0;i<pts.length;i++) if(cum[i]>d0&&cum[i]<d1) out.push(pts[i]);
    const p1=P.at(d1); out.push([p1.x,p1.z]); return out; }
  // The piece of track inside one cell as a polyline from its "from" side to its "to" side (neighbour cells).
  function cellSegment(tracks, cur, G=TRACK_GRID, corners=trackCorners(tracks)){
    const c=cellCenter(cur,G), half=d=>[c[0]+d[0]*G.sx/2, c[1]+d[1]*G.sz/2];
    const role=corners.roles.get(key(cur));
    if(role){
      const {bend,dA,dB}=role, o=cellCenter(bend,G), lenOf=d=>2.5*(d[0]?G.sx:G.sz);
      const world=([a,b])=>[o[0]+dA[0]*a+dB[0]*b, o[1]+dA[1]*a+dB[1]*b];
      const pts=cornerCurve(lenOf(dA),lenOf(dB)).map(world), P=polyPath(pts);
      // split points: where the curve leaves the outer arm cells (1.5 cells from the corner); the middle in thirds
      const cum=[0]; for(let i=1;i<pts.length;i++) cum.push(cum[i-1]+Math.hypot(pts[i][0]-pts[i-1][0],pts[i][1]-pts[i-1][1]));
      const local=cornerCurve(lenOf(dA),lenOf(dB)), limA=1.5*(dA[0]?G.sx:G.sz), limB=1.5*(dB[0]?G.sx:G.sz);
      const cross=(i,f)=>{ const a=f(local[i-1]), b=f(local[i]); return a*b<=0 && a!==b ? cum[i-1]+(cum[i]-cum[i-1])*a/(a-b) : null; };
      let s1=0, s4b=P.length;
      for(let i=1;i<local.length;i++){ const v=cross(i,p=>p[0]-limA); if(v!==null){ s1=v; break; } }
      for(let i=local.length-1;i>0;i--){ const v=cross(i,p=>p[1]-limB); if(v!==null){ s4b=v; break; } }
      const cuts=[0,s1,s1+(s4b-s1)/3,s1+2*(s4b-s1)/3,s4b,P.length], i=['A2','A1','bend','B1','B2'].indexOf(role.role);
      const order=[add(bend,dA,3),add(bend,dA,2),add(bend,dA),bend,add(bend,dB),add(bend,dB,2),add(bend,dB,3)];
      return {pts:subPath(pts,cuts[i],cuts[i+1]), from:order[i], to:order[i+2], corner:role};
    }
    const ds=DIRS.filter(d=>tracks.has(key(add(cur,d))));
    const axis=ds.length&&ds.every(d=>!d[0])?[0,1]:[1,0];
    return {pts:[half([-axis[0],-axis[1]]),half(axis)], from:add(cur,axis,-1), to:add(cur,axis)};
  }
  // Path of a tram through track cell `cur`, entering from `prev`, leaving towards `next`: the cell's piece of the
  // original track (straight, or its part of the corner curve), half of it at a start/end, there and back at a dead end.
  // at(d) → {x, z, heading}; heading = atan2(dx, dz) of the motion.
  function trackPath(cur, prev, next, tracks, G=TRACK_GRID){
    const same=(a,b)=>!!a&&!!b&&a[0]===b[0]&&a[1]===b[1];
    const corners=trackCorners(tracks), role=corners.roles.get(key(cur)), nbs=DIRS.filter(d=>tracks.has(key(add(cur,d))));
    let seg;
    if(!role && nbs.length>2 || (!role && nbs.length===2 && nbs[0][0]!==-nbs[1][0])){         // junction / unfinished bend: via the centre
      const c=cellCenter(cur,G), edge=o=>{ const d=[o[0]-cur[0],o[1]-cur[1]]; return [c[0]+d[0]*G.sx/2, c[1]+d[1]*G.sz/2]; };
      seg={pts:[prev?edge(prev):c, c, next?edge(next):c].filter((p,i,a)=>!i||p[0]!==a[i-1][0]||p[1]!==a[i-1][1]), from:prev, to:next};
      if(seg.pts.length<2) seg.pts=[c,c];
      return polyPath(seg.pts);
    }
    seg=cellSegment(tracks,cur,G,corners);
    let pts=seg.pts;
    if(same(prev,seg.to)||(!prev&&same(next,seg.from))) pts=[...pts].reverse();
    const P=polyPath(pts), mid=P.length/2;
    if(!next) return polyPath(subPath(pts,0,mid));
    if(!prev) return polyPath(subPath(pts,mid,P.length));
    if(same(prev,next)){ const go=subPath(pts,0,mid), back=[...go].reverse(), path=polyPath([...go,...back.slice(1)]); path.reverse=true; return path; }
    return P;
  }
  // Cut a triangle soup ({pos,nor,uv} flat arrays, 3 vertices per triangle) to the half-planes nx·x + nz·z ≤ d
  // (Sutherland–Hodgman, every attribute interpolated). Used to cut track pieces out of the original street slab.
  function clipSoupXZ(soup, planes){
    const out={pos:[],nor:[],uv:[]};
    const vert=i=>({p:soup.pos.slice(i*3,i*3+3), n:soup.nor.slice(i*3,i*3+3), t:soup.uv.slice(i*2,i*2+2)});
    const lerp=(a,b,u)=>({p:a.p.map((v,k)=>v+(b.p[k]-v)*u), n:a.n.map((v,k)=>v+(b.n[k]-v)*u), t:a.t.map((v,k)=>v+(b.t[k]-v)*u)});
    for(let t=0;t<soup.pos.length/9;t++){
      let poly=[vert(t*3),vert(t*3+1),vert(t*3+2)];
      for(const [nx,nz,d] of planes){
        const f=v=>nx*v.p[0]+nz*v.p[2]-d, next=[];
        for(let i=0;i<poly.length;i++){
          const a=poly[i], b=poly[(i+1)%poly.length], fa=f(a), fb=f(b);
          if(fa<=0) next.push(a);
          if(fa<=0!==fb<=0) next.push(lerp(a,b,fa/(fa-fb)));
        }
        poly=next; if(poly.length<3) break;
      }
      for(let i=1;i+1<poly.length;i++) for(const v of [poly[0],poly[i],poly[i+1]]){ out.pos.push(...v.p); out.nor.push(...v.n); out.uv.push(...v.t); }
    }
    return out;
  }
  // Straight-edge painting for tracks: the stroke sticks to one axis; leaving that line by a whole cell makes a
  // clean 90° bend at the last cell on the line. Returns the cells to add (in order) and the new stroke state.
  function trackStroke(state, cellAt){
    const st=state||{anchor:cellAt, axis:null, last:cellAt}, out=[];
    if(!state) return {state:st, cells:[cellAt]};
    const axisOf=(a,b)=>Math.abs(b[0]-a[0])>=Math.abs(b[1]-a[1])?0:1;
    if(st.axis===null){ if(cellAt[0]===st.anchor[0]&&cellAt[1]===st.anchor[1]) return {state:st,cells:[]}; st.axis=axisOf(st.anchor,cellAt); }
    const off=Math.abs(cellAt[1-st.axis]-st.anchor[1-st.axis]);
    const walk=(from,to)=>{ const k=st.axis, step=Math.sign(to[k]-from[k]); const p=[...from];
      while(p[k]!==to[k]){ p[k]+=step; out.push([...p]); } return p; };
    if(off>=1){                                          // bend where the pointer is along the old line, then follow the new axis
      const corner=[...st.anchor]; corner[st.axis]=cellAt[st.axis];
      st.last=walk(st.last,corner); st.anchor=[...corner]; st.axis=1-st.axis;
      const proj=[...corner]; proj[st.axis]=cellAt[st.axis];
      st.last=walk(st.last,proj);
    } else {
      const proj=[...st.anchor]; proj[st.axis]=cellAt[st.axis];
      st.last=walk(st.last,proj);
    }
    return {state:st, cells:out};
  }
  function snapToGrid(v, step){ return step>0 ? Math.round(v/step)*step : v; }
  // Layout file of the builder. Validates against the catalog so a layout never references unknown assets/houses.
  function validateLayout(layout, catalog){
    const errors=[];
    if(!layout || layout.version!==1 || !Array.isArray(layout.items)) return ['neplatný formát (čekám {version:1, items:[]})'];
    // items may carry children (parts placed on them, p/r local to the parent)
    const check=(it,path,depth)=>{
      if(!it || typeof it!=='object'){ errors.push(`${path}: není objekt`); return; }
      if(it.asset && !catalog.assets.has(it.asset)) errors.push(`${path}: neznámý asset ${it.asset}`);
      if(it.house && !catalog.houses.has(it.house)) errors.push(`${path}: neznámý dům ${it.house}`);
      if(!it.asset && !it.house && !it.custom) errors.push(`${path}: chybí asset/house/custom`);
      if(it.custom){ for(const m of validateCustom(it.custom)) errors.push(`${path}: ${m}`); if(depth>0) errors.push(`${path}: dům nemůže stát na jiném objektu`); }
      if(it.house && !['raw','turnkey','bare','full'].includes(it.mode)) errors.push(`${path}: mode musí být raw/turnkey/bare/full`);
      if(it.house && depth>0) errors.push(`${path}: dům nemůže stát na jiném objektu`);
      if(!Array.isArray(it.p) || it.p.length!==3 || !it.p.every(Number.isFinite)) errors.push(`${path}: chybná pozice`);
      if(!Number.isFinite(it.r)) errors.push(`${path}: chybná rotace`);
      if(it.children!==undefined){
        if(!Array.isArray(it.children)) errors.push(`${path}: children musí být pole`);
        else it.children.forEach((c,i)=>check(c,`${path}.${i}`,depth+1));
      }
    };
    layout.items.forEach((it,i)=>check(it,`#${i}`,0));
    if(layout.tracks!==undefined){
      if(!Array.isArray(layout.tracks)) errors.push('tracks musí být pole');
      else layout.tracks.forEach((t,i)=>{ if(!Array.isArray(t)||t.length<2||t.length>3||!Number.isInteger(t[0])||!Number.isInteger(t[1])||(t.length===3&&!['original','sleepers'].includes(t[2]))) errors.push(`kolej #${i}: čekám [x,z] nebo [x,z,"original"|"sleepers"]`); });
    }
    if(layout.tiles!==undefined){
      if(!Array.isArray(layout.tiles)) errors.push('tiles musí být pole');
      else layout.tiles.forEach((t,i)=>{ if(!Array.isArray(t)||t.length!==3||!Number.isInteger(t[0])||!Number.isInteger(t[1])||!TILE_TYPES.includes(t[2])) errors.push(`dlaždice #${i}: čekám [x,z,"road"|"sidewalk"]`); });
    }
    return errors;
  }

  // ---- Phase 2R: player-designed houses ----
  // Footprint polygon (x,z, counter-clockwise seen from above, centred on 0,0) for a house of width w and depth d.
  const CUSTOM_SHAPES=['rect','square','hexagon','triangle','lshape'];
  const CUSTOM_ROOFS=['flat','pyramid','gable'];
  function customFootprint(shape,w,d){
    const hw=w/2, hd=(shape==='square'?w:d)/2;
    // regular hexagon with flat front/back (vertices at 0°, 60°…), stretched to exactly w × d
    if(shape==='hexagon') return Array.from({length:6},(_,i)=>{ const a=i*Math.PI/3; return [Math.cos(a)*hw,Math.sin(a)*hd/Math.sin(Math.PI/3)].map(v=>+v.toFixed(6)); });
    if(shape==='triangle') return [[0,-hd],[hw,hd],[-hw,hd]];
    if(shape==='lshape') return [[-hw,-hd],[0,-hd],[0,0],[hw,0],[hw,hd],[-hw,hd]];
    return [[-hw,-hd],[hw,-hd],[hw,hd],[-hw,hd]];
  }
  function polygonArea(pts){ let a=0; for(let i=0;i<pts.length;i++){ const [x1,z1]=pts[i], [x2,z2]=pts[(i+1)%pts.length]; a+=x1*z2-x2*z1; } return a/2; }
  function validateCustom(c){
    const e=[];
    if(!c||typeof c!=='object') return ['custom není objekt'];
    if(!CUSTOM_SHAPES.includes(c.shape)) e.push(`neznámý tvar ${c.shape}`);
    if(!CUSTOM_ROOFS.includes(c.roof)) e.push(`neznámá střecha ${c.roof}`);
    for(const [k,lo,hi] of [['w',40,600],['d',40,600],['floors',1,12]]) if(!Number.isFinite(c[k])||c[k]<lo||c[k]>hi) e.push(`${k} mimo ${lo}–${hi}`);
    for(const k of ['color','roofColor']) if(!/^#[0-9a-f]{6}$/i.test(c[k]||'')) e.push(`${k} musí být #rrggbb`);
    if(c.wallTex!==undefined && !['color','plaster','tiles','brick','corrugated','mosaic','wood','panel'].includes(c.wallTex)) e.push(`neznámý povrch zdí ${c.wallTex}`);
    if(c.roofTex!==undefined && !['color','redtile','greentile','concrete'].includes(c.roofTex)) e.push(`neznámý povrch střechy ${c.roofTex}`);
    return e;
  }

  const api={CATEGORIES, classifyName, suggestPartCategory, connectedTriangleComponents, trianglesInAABB, AssetRegistry, groupLogicalAssets, isOutlineComponent, classifyAsset, assetKey, attachTypeFor, assetPivot, pixelDiff, segmentHouses, surfacePlacement, snapToGrid, validateLayout, facingFromWall, facingForAsset, rotationToFace, snapFootprint, customFootprint, polygonArea, validateCustom, CUSTOM_SHAPES, CUSTOM_ROOFS, TILE_TYPES, trackNeighbours, trackStep, trackPath, trackStroke, trackCorners, cellSegment, cornerCurve, cellCenter, cellAt, TRACK_GRID, CORNER, clipSoupXZ};
  if(typeof module!=='undefined' && module.exports) module.exports=api;
  global.Phase2Core=api;
})(typeof window!=='undefined'?window:globalThis);
