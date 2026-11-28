"""Discharge residual intervals by fixing required prime powers out of order."""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
import json
import sys
from unitary_tail_frontier import first_power, is_power

SMALL=[p for p in range(3,4000,2) if all(p%d for d in range(3,isqrt(p)+1,2))]

@lru_cache(maxsize=1)
def more_primes():
    n=1000000
    mark=bytearray([1])*(n+1)
    for p in range(2,isqrt(n)+1):
        if mark[p]:
            mark[p*p::p]=bytes((n-p*p)//p+1)
    return [p for p in range(2,n+1) if mark[p]]

@lru_cache(maxsize=16384)
def prime_divisor(n):
    if n<=1:
        return None
    for p in more_primes():
        if p*p>n:
            return n
        if n%p==0:
            return p
    return None

@lru_cache(maxsize=512)
def extended_trial(n):
    if n<=1 or n>10**15:
        return None
    if n%2==0:
        return 2
    for trial in range(3,isqrt(n)+1,2):
        if n%trial==0:
            return trial
    return n

def absolute_cap(P,D,k):
    # The least component x has x <= P*(2^k-1)/(2D-P) by the
    # binomial expansion. For the next prefix its positive gap is >= 1.
    g=2*D-P
    while k>2:
        x=P*((1<<k)-1)//g
        P,D=P*(x+1),D*x
        g=1
        k-=1
    return (P+2*D*P)//g


def calculate(rec,stats,hits,gaps):
    index,L,H,k,old,num,den,required,last=rec
    P,D=int(num),int(den)
    old={int(p):e for p,e in old.items()}
    req={int(p):e for p,e in required.items()}
    free=k-len(req)
    assert free>=2 and k>=2
    chosen=[]

    def recurse(P,D,req,free,bases,hit_hi):
        k=len(req)+free
        g=2*D-P
        if g<=0:
            return
        m=P//gcd(P,2)
        if gcd(m,prod(bases))!=1:
            return
        fixed={p:first_power(p,p**e,max(L,P//g+1)) for p,e in req.items()}
        low=max(L,P//g+1)
        minima=[*fixed.values(),*([low]*free)]
        if P*prod(v+1 for v in minima)<2*D*prod(minima):
            return
        if k==2 and not fixed:
            stats['terminal']+=1
            # m divides XY. For the smaller X the partner Y is at least sqrt(m).
            ymin=max(low,isqrt(m-1)+1)
            hi=(P+isqrt(2*D*P))//g
            if not hit_hi:
                hi=min(H,hi)
            if g*ymin>P:
                hi=min(hi,P*(ymin+1)//(g*ymin-P))
            if hi<low:
                return
            if hi-low<=1200:
                for x in range(low|1,hi+1,2):
                    y,rem=divmod(P*(x+1),g*x-P)
                    if not rem and y>=x:
                        hits.append((index,chosen.copy(),x,y))
                return

        if not fixed:
            if m==1:
                # P <= 2. Since P/D < 2 and all remaining factors exceed
                # two million, the exact upper-product test already rules this out.
                raise AssertionError((P,D,k))
            p=next((v for v in SMALL if m%v==0),None)
            if p is None:
                shifts=[x+1 for _,x in chosen]+[b**e+1 for b,e in old.items()]
                ds=sorted({gcd(m,shift) for shift in shifts}|{m})
                p=next((v for d in ds if (v:=prime_divisor(d)) is not None),None)
                if p is None:
                    p=next((v for d in ds if (v:=extended_trial(d)) is not None),None)
            if p is None:
                gaps.append((index,k,P.bit_length(),chosen.copy()))
                return
            fixed={p:first_power(p,p,low)}
            req={p:1}
            free-=1

        if k==2:
            # At least one base is compulsory. Its partner is uniquely determined.
            p=max(fixed)
            others=[q for q in fixed if q!=p]
            q=others[0] if others else None
            ylo=fixed[q] if q is not None else low
            hi=(P+2*D*P)//g
            if g*ylo>P:
                hi=min(hi,P*(ylo+1)//(g*ylo-P))
            x=fixed[p]
            while x<=hi:
                y,rem=divmod(P*(x+1),g*x-P)
                if not rem and y>=ylo and is_power(y,q):
                    hits.append((index,chosen.copy(),x,y))
                x*=p
            return

        cap=absolute_cap(P,D,k)
        options=[]
        for p,x in fixed.items():
            floors=[v for q,v in fixed.items() if q!=p]+[low]*free
            A=P*prod(v+1 for v in floors)
            B=2*D*prod(floors)-A
            hi=min(cap,A//B) if B>0 else cap
            vals=[]
            while x<=hi:
                vals.append(x)
                x*=p
            options.append((len(vals),p,vals))
        _,p,vals=min(options)
        rest={q:e for q,e in req.items() if q!=p}
        for x in vals:
            a,b=P*(x+1),D*x
            d=gcd(a,b)
            chosen.append((p,x))
            recurse(a//d,b//d,rest,free,bases|{p},hit_hi or x<=H)
            chosen.pop()

    recurse(P,D,req,free,set(old),False)


if __name__=='__main__':
    source=json.loads(Path(sys.argv[1]).read_text())
    stats=Counter()
    hits=[]
    gaps=[]
    for rec in source['unexamined']:
        stats['intervals']+=1
        calculate(rec,stats,hits,gaps)
    print(json.dumps(dict(stats=stats,candidates=hits,unresolved=gaps)))
