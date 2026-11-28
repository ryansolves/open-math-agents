// Exact equal-degree multiplicities. N is the last point of the interval 0..N.
'use strict';
const fs = require('node:fs'), path = require('node:path');
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function parameters(k){
  const m=k-1,h=m/2,span=h*(h+1)-1;
  let L=1;for(let i=2;i<=m;i++)L=L*i/gcd(L,i);
  return {m,h,L,span,limit:m*(2*L+2*span)};
}
function degrees(k,N){
  const {m,h}=parameters(k), values=new Int32Array((N>>1)+1);
  for(let x=0;2*x<=N;x++){
    const right=N-x;
    let v=Math.floor(x/h)+Math.floor(x/m)+Math.floor(right/m);
    for(let i=1;i<h;i++){
      const b=m-i;
      v+=Math.floor(x/b)+Math.min(Math.floor(x/i),Math.floor(right/b));
    }
    values[x]=v;
  }
  return values;
}
function direct(k,N){
  const v=new Int32Array(N+1);
  for(let d=1;(k-1)*d<=N;d++)
    for(let a=0;a+(k-1)*d<=N;a++)
      for(let j=0;j<k;j++)v[a+j*d]++;
  return v;
}
function run(k){
  const params=parameters(k);
  let maximum=0,witness;
  for(let N=0;N<=params.limit;N++){
    const v=degrees(k,N);
    if(N<=65){
      const independent=direct(k,N);
      for(let x=0;x<=N;x++)
        if(independent[x]!==v[Math.min(x,N-x)])throw Error('slot count disagrees with enumeration');
    }
    const hist=new Int32Array(k*(N+1)+1);
    for(let x=0;2*x<=N;x++){
      const degree=v[x];hist[degree]+=2*x===N?1:2;
      if(hist[degree]>maximum){
        maximum=hist[degree];witness={N,degree};
      }
    }
  }
  const {N,degree}=witness, v=degrees(k,N);
  const sites=Array.from({length:N+1},(_,i)=>i).filter(x=>v[Math.min(x,N-x)]===degree);
  if(sites.length!==maximum)throw Error('wrong witness');
  return {k,...params,maximum,N,degree,sites};
}
if(require.main===module){
  const results=[3,5,7,9,11].map(run);
  console.log(JSON.stringify(results,null,2));
  fs.writeFileSync(path.join(__dirname,'loop-ap-degree-levels.json'),JSON.stringify(results,null,2));
}
module.exports={parameters,degrees,direct,run};
