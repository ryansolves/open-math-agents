"""Find finite certificates excluding all odd multiples of an exponent in a fixed single-3 core."""
from array import array
from math import isqrt
from collections import deque
import json
from pathlib import Path

root=Path(__file__).resolve().parent
def sieve(n):
    sp=array('I',range(n+1))
    for p in range(2,isqrt(n)+1):
        if sp[p]==p:
            for j in range(p*p,n+1,p):
                if sp[j]==j: sp[j]=p
    return sp

def factors(n,sp):
    out={}
    while n>1:
        p=sp[n]
        n//=p
        out[p]=out.get(p,0)+1
    return out

def search(maxd,limit):
    sp=sieve(limit+1)
    seeds={d:[] for d in range(1,maxd+1,2)}
    for p in range(5,limit+1,2):
        if sp[p]!=p or p%8 in (5,7): continue
        o=p-1
        for r in factors(p-1,sp):
            while o%r==0 and pow(2,o//r,p)==1: o//=r
        if o%4!=2 or o//2>maxd: continue
        t=o//2
        for d in range(t,maxd+1,2*t): seeds[d].append((p,t))
    def obstruction(d):
        # A label denotes a separate factor of the product on the left.
        # Keep a path to each known prime to obtain a short independently replayable witness.
        queue=deque([(41,[['three',41]])]+[(p,[['two',p]]) for p,_ in seeds[d]])
        known={}
        best=None
        while queue:
            p,path=queue.popleft()
            if p in known:
                if path[-1]==known[p][-1]: continue
                witness=[known[p],path]
                if best is None or sum(map(len,witness))<sum(map(len,best)): best=witness
                continue
            known[p]=path
            for q,e in factors(p+1,sp).items():
                if q<5: continue
                nex=path+[[p,q]]
                if e>=2:
                    witness=[nex]
                    if best is None or len(nex)<sum(map(len,best)): best=witness
                queue.append((q,nex))
        return best
    excluded={}
    for d in seeds:
        if any(d%v==0 for v in excluded): continue
        w=obstruction(d)
        if w: excluded[d]=w
    return excluded

if __name__=="__main__":
    data=search(2501,300000)
    (root/"core764-obstructions.json").write_text(json.dumps(data,indent=1)+"\n")
    print("Minimal excluded odd divisors in this search:",len(data))
    print(list(data)[:90])
