const fs=require('node:fs'), path=require('node:path');
const maxima={25:18,26:18,27:19,28:20,29:21};
const cache=new Map();
function fiber(length,size) {
  const key=[length,size].join();
  if(cache.has(key)) return cache.get(key);
  const result=[], ends=Array.from({length},()=>[]);
  for(let end=0;end<length;end++) for(let d=1;4*d<=end;d++)
    ends[end].push([1,2,3,4].reduce((m,j)=>m|(1<<(end-j*d)),0));
  function visit(i,mask,count) {
    if(count===size){result.push(mask);return;}
    if(i===length || count+length-i<size) return;
    if(ends[i].every(m=>(mask&m)!==m)) visit(i+1,mask|(1<<i),count+1);
    visit(i+1,mask,count);
  }
  visit(0,0,0);cache.set(key,result);return result;
}
if(require.main===module) for(const [n,b] of Object.entries(maxima)) {
  console.log(n,b,fiber(Number(n),b).length,fiber(Number(n),b-1).length);
}
module.exports={fiber,maxima};
