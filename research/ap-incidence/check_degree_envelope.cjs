// A point's correction to the central pair formula is nondecreasing on the left.
// Consequently any equal-degree subsequence is weakly decreasing in this envelope.
const {parameters}=require('./verify_ap_degree_levels.cjs');
function envelope(k,flag){
  const {h,m,L,span}=parameters(k),end=L+span;
  const left=Array.from({length:h},(_,i)=>Uint8Array.from({length:end},(_,x)=>x%(h+i+1)));
  const base=Int32Array.from({length:end},(_,x)=>Math.floor(x/h)+h);
  let best=0,when,levelBest=0,witness;
  const scores=new Uint8Array(end),state=new Int16Array(Math.floor(end/h)+h+2);
  const freq=new Uint8Array(state.length);
  for(let N=0;N<L;N++){
    scores.fill(0);state.fill(0);freq.fill(0);
    for(let j=0;j<h;j++){
      const rem=N%(h+j+1), row=left[j];
      for(let x=0;x<end;x++)scores[x]+=row[x]>rem?1:0;
    }
    for(let x=0;x<end;x++){
      const peak=base[x],v=peak-scores[x];
      if(++freq[v]>levelBest){
        levelBest=freq[v];
        witness={residue:N,level:v};
      }
      let next=1;
      for(let i=v;i<=peak;i++)next=Math.max(next,1+state[i]);
      state[v]=next;
      if(flag && x>=span && next>=flag.threshold)flag.visit(N,x%L,next);
      if(next>best){best=next;when={N,x};}
    }
  }
  const t=3*h+4, N=witness.residue+2*t*L, candidates=[];
  for(let x=0;x<end;x++){
    let v=base[x];
    for(let j=0;j<h;j++)if(left[j][x]>witness.residue%(h+j+1))v--;
    if(v===witness.level)candidates.push(x+(t-2)*L);
  }
  const degree=x=>Math.floor(x/h)+Array.from({length:h},(_,j)=>{
    const b=m-j;
    return Math.floor(x/b)+(j?Math.min(Math.floor(x/j),Math.floor((N-x)/b)):Math.floor((N-x)/b));
  }).reduce((a,b)=>a+b,0);
  if(candidates.length!==levelBest || candidates.some(x=>2*x>=N || degree(x)!==degree(candidates[0])))
    throw Error('central witness failed');
  return {k,upper:2*best,lower:2*levelBest,when,N,degree:degree(candidates[0]),leftSites:candidates};
}
if(require.main===module){
  const results=process.argv.slice(2).map(Number).map(envelope);
  require('node:fs').writeFileSync(require('node:path').join(__dirname,'loop-ap-envelope.json'),JSON.stringify(results,null,2));
  console.log(results.map(({k,lower,upper})=>({k,lower,upper})));
}
module.exports={envelope};
