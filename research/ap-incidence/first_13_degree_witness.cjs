// Locate the first violation of the paper's value 36 using the envelope upper bound.
const {envelope}=require('./check_degree_envelope.cjs');
const fs=require('node:fs'),path=require('node:path');
const L=27720,span=41,k=13;
let firstViolation=null,first38=null, flagged=0;
function degree(N,x){
  let val=Math.floor(x/6)+Math.floor(x/12)+Math.floor((N-x)/12);
  for(let j=1;j<6;j++){
    const b=12-j;
    val+=Math.floor(x/b)+Math.min(Math.floor(x/j),Math.floor((N-x)/b));
  }
  return val;
}
const universal=envelope(k,{threshold:19,visit:(R,s)=>{
  flagged++;
  for(let N=R;N<=(first38?.N??142027);N+=L)
    for(let x=s;2*x<=N;x+=L){
      const d=degree(N,x),left=[];
      for(let y=Math.max(0,x-span);y<=x;y++)if(degree(N,y)===d)left.push(y);
      const points=[...new Set([...left,...left.map(y=>N-y)])].sort((a,b)=>a-b);
      if(points.length>36 && (!firstViolation||N<firstViolation.N))
        firstViolation={N,degree:d,points};
      if(points.length>=38 && (!first38||N<first38.N))first38={N,degree:d,points};
    }
}});
if(universal.upper!==38||!first38||!firstViolation)throw Error('unexpected certificate');
const data={firstViolation,first38,flagged,upper:universal.upper};
fs.writeFileSync(path.join(__dirname,'loop-first13.json'),JSON.stringify(data,null,2));
console.log(JSON.stringify(data));
