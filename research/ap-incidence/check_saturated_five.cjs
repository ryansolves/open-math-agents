const {fiber}=require('./search_five_slices.cjs');
const masks=fiber(28,20);
if(masks.length!==12 || fiber(28,21).length!==0)throw Error('wrong saturation table');
const pop=x=>{let n=0;while(x){x&=x-1;n++;}return n;};
const full=(1<<28)-1;
const chunkBest=new Map();
const ap=Array.from({length:28},()=>[]);
for(let d=1;4*d<28;d++) for(let a=0;a+4*d<28;a++){
  const m=[0,1,2,3,4].reduce((s,j)=>s|1<<(a+j*d),0);
  for(let j=0;j<5;j++)ap[a+j*d].push(m);
}
function canFit(bits,t) {
  const available=pop(bits);
  if(available<t || t>20)return false;
  if(t<=4)return true;
  if(t===20)return masks.some(s=>(s&bits)===s);
  const key=bits*32+t;
  if(chunkBest.has(key))return chunkBest.get(key);
  let partial=0,hit=0;
  for(let i=0;i<28;i++)for(const edge of ap[i]){
    if((edge&bits)!==edge)continue;
    if(!hit)hit=edge;
    if(!(edge&partial)){partial|=edge;if(pop(partial)/5>available-t)return false;}
  }
  let possible=!hit;
  while(hit && !possible){const b=hit&-hit;hit^=b;possible=canFit(bits^b,t);}
  if(chunkBest.size<300000)chunkBest.set(key,possible);
  return possible;
}
function compatible(neighbors,s,t){
  function choose(start,selected,remaining,need){
    if(!need){
      if(!canFit(remaining,t))return null;
      for(let i=0;i<28;i++)if((remaining&(1<<i)) && canFit(remaining^(1<<i),t))remaining^=1<<i;
      return [selected,remaining];
    }
    for(let i=start;i<=28-need;i++){
      const avail=remaining&neighbors[i];
      if(pop(avail)<t)continue;
      const a=selected|1<<i;
      if(!ap[i].some(e=>(e&a)===e)){
        const result=choose(i+1,a,avail,need-1);
        if(result)return result;
      }
    }
    return false;
  }
  return choose(0,0,full,s);
}
const target=Number(process.argv[2]||21);
let tested=0, found=false;
for(let l=0;l<5;l++) for(let r=l+1;r<5;r++) {
  const sat=[0,1,2,3,4].filter(v=>v!==l && v!==r), clauses=[];
  for(let d=1;4*d<140;d++)if(d%5)for(let a=0;a+4*d<140;a++){
    const row=[];
    for(let j=0;j<5;j++){const t=a+j*d;row[t%5]=Math.floor(t/5);}
    clauses.push([...sat.map(v=>1<<row[v]),row[l],row[r]]);
  }
  for(const A of masks)for(const B of masks)for(const C of masks){
    tested++;
    const allowedL=new Int32Array(28).fill(full),allowedR=new Int32Array(28).fill(full);
    for(const [a,b,c,i,j] of clauses)if((a&A)&&(b&B)&&(c&C)){
      allowedL[j]&=~(1<<i);allowedR[i]&=~(1<<j);
    }
    for(let s=1;s<=Math.floor(target/2);s++){
      let result=compatible(allowedR,s,target-s);
      if(!result){
        const opposite=compatible(allowedL,s,target-s);
        if(opposite)result=[opposite[1],opposite[0]];
      }
      if(!result)continue;
      const rows=[];[rows[l],rows[r]]=result;[rows[sat[0]],rows[sat[1]],rows[sat[2]]]=[A,B,C];
      console.log(JSON.stringify({target,rows,s,tested,possible:true}));
      found=true;break;
    }
    if(found)process.exit(0);
  }
}
console.log(JSON.stringify({tested,bothNonemptyUpper:60+target-1}));
