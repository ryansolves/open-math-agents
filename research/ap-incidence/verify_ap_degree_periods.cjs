// The paper uses n=N+1. Compute the least period and the first permanent shift.
'use strict';
const {parameters,degrees}=require('./verify_ap_degree_levels.cjs');
const fs=require('node:fs'),path=require('node:path');
function centerMaximum(k,N){
  const h=(k-1)/2,m=2*h,W=h*(h+1)-1;
  let result=0;
  for(let x=Math.max(0,Math.floor(N/2)-W);2*x<=N;x++){
    let v=Math.floor(x/h)+Math.floor(x/m)+Math.floor((N-x)/m);
    for(let j=1;j<h;j++) v+=Math.floor(x/(m-j))+Math.min(Math.floor(x/j),Math.floor((N-x)/(m-j)));
    result=Math.max(result,v);
  }
  return result;
}
function run(k){
  const {m,L,span}=parameters(k);
  const stable=m*(span+1),T=2*L;
  const values=Array.from({length:stable+2*T+2},(_,N)=>centerMaximum(k,N));
  for(let i=0;i<=stable;i++) if(Math.max(...degrees(k,i))!==values[i])throw Error('central band');
  const D=values[stable+T]-values[stable];
  for(let i=stable;i+T<values.length;i++)if(values[i+T]-values[i]!==D)throw Error('period bound');
  const word=Array.from({length:T},(_,i)=>values[stable+i+1]-values[stable+i]);
  let period=T;
  for(let d=1;d<T;d++)if(T%d===0 && word.every((v,i)=>v===word[(i+d)%T])){period=d;break;}
  const increment=values[stable+period]-values[stable];
  let start=0;
  for(let N=0;N<stable+T;N++)if(values[N+period]-values[N]!==increment)start=N+1;
  return {k,boundN:stable,period,increment,firstN:start,firstIntervalLength:start+1};
}
const results=[3,5,7,9,11,13].map(run);
fs.writeFileSync(path.join(__dirname,'loop-ap-degree-periods.json'),JSON.stringify(results,null,2));
console.log(results);
