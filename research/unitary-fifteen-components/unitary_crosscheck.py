"""Independent verification with the power of two in the sorted list."""
from functools import lru_cache
from math import gcd, isqrt, prod
from collections import Counter
import json
import sys

@lru_cache(None)
def factor(x):
    factors=[]
    i=2
    while i*i<=x:
        e=0
        while x%i==0:
            e+=1
            x//=i
        if e:
            factors.append((i,e))
        i=3 if i==2 else i+2
    if x>1:
        factors.append((x,1))
    return tuple(factors)

def run(t, fixed_three=None):
    if fixed_three is not None and fixed_three < 2:
        raise ValueError("the fixed exponent of three must be at least two")
    preset=[] if fixed_three is None else [3**fixed_three]
    found=[]
    stats=Counter()
    def branch(row,num,den,bases,supply):
        stats["nodes"]+=1
        r=t+1-len(preset)-len(row)
        start=1+max(row,default=1)
        K=2*den-num
        if K<=0:
            return
        demands=dict(supply)
        # The equality has one extra factor 2 on its denominator side;
        # every remaining odd component supplies another factor 2 above.
        demands[2]=max(1,demands.get(2,0)+r-int(2 not in bases)-1)
        demands[3]=max(2,demands.get(3,0))
        if any(bases[p]<demands.get(p,0) for p in bases):
            return
        fixed={p:e for p,e in demands.items() if p not in bases and e>0}
        if len(fixed)>r:
            return
        def floors(x):
            out=[]
            for p,e in fixed.items():
                v=p**e
                while v<x:
                    v*=p
                out.append(v)
            # The free entries are odd (2 is already assigned or forced)
            # and all different.
            first=x|1
            return out+[first+2*i for i in range(r-len(out))]
        def possible(x):
            v=floors(x)
            return num*prod(1+i for i in v)>=2*den*prod(v)
        if not possible(start):
            return
        if r==1:
            v,mod=divmod(num,K)
            if not mod and v>=start and len(factor(v))==1:
                p,e=factor(v)[0]
                if p not in bases and all(p==b and e>=j for b,j in fixed.items()):
                    found.append(sorted(preset+row+[v]))
            return
        hi=start
        while possible(hi):
            hi*=2
        lo=start
        while lo+1<hi:
            mid=(lo+hi)//2
            if possible(mid):
                lo=mid
            else:
                hi=mid
        if len(fixed)==r:
            options=[]
            for p,e in fixed.items():
                v=p**e
                while v<hi:
                    if v>=start:
                        options.append(v)
                    v*=p
        elif r==2:
            # y+1 and x+1 need not be factored. Enumerate divisors of
            # 2*num*den in (K*x-num)(K*y-num)=2*num*den.
            count=Counter({2:1})
            for v in preset+row:
                for w in [v,v+1]:
                    count.update(dict(factor(w)))
            # Work with the unreduced prefix product, whose factors are known.
            P=prod(x+1 for x in preset+row)
            D=prod(preset+row)
            gap=2*D-P
            cap=isqrt(2*P*D)
            # Prefer a direct interval scan whenever it is shorter.
            if hi-start<200000:
                options=range(start,hi)
            else:
                divisors=[1]
                for p,e in count.items():
                    divisors=[d*p**j for d in divisors for j in range(e+1) if d*p**j<=cap]
                options=[(d+P)//gap for d in divisors if (d+P)%gap==0 and start<=(d+P)//gap<hi]
        else:
            if hi-start>2000000:
                raise RuntimeError(("unverified interval",t,row,start,hi))
            options=range(start,hi)
        for v in options:
            if r==2:
                if K*v<=num:
                    continue
                y,rem=divmod(num*(v+1),K*v-num)
                if rem or y<=v:
                    continue
            f=factor(v)
            if len(f)!=1:
                continue
            p,e=f[0]
            if p in bases or e<fixed.get(p,0):
                continue
            if p==3 and e<2:
                continue
            new=supply.copy()
            new.update(dict(factor(v+1)))
            a,b=num*(v+1),den*v
            g=gcd(a,b)
            branch(row+[v],a//g,b//g,{**bases,p:e},new)
    if preset:
        power=preset[0]
        branch([],power+1,power,{3:fixed_three},Counter(dict(factor(power+1))))
    else:
        branch([],1,1,{},Counter())
    result=dict(count=t, solutions=found, stats=stats)
    if fixed_three is not None:
        result["fixed_three_exponent"]=fixed_three
    return result

if __name__=="__main__":
    for t in map(int,sys.argv[1:]):
        print(json.dumps(run(t)),flush=True)
