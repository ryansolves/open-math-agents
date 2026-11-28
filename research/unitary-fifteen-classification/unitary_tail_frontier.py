"""Reopen large-component intervals with at most one unspecified prime base."""
from collections import Counter
from math import gcd, prod
from pathlib import Path
import argparse
import gzip
import json
from unitary_tail_seed import factors


def first_power(base, value, floor):
    if base is None:
        return max(value,floor)
    while value<floor:
        value*=base
    return value


def is_power(x,p):
    if p is None:
        return True
    while x%p==0:
        x//=p
    return x==1


def solve(row, missing, limit, stats):
    powers={}
    used=Counter()
    for x in row:
        (p,e),=factors(x).items()
        powers[p]=e
        used.update(factors(x+1))
    r=15-len(row)
    expected={p:e for p,e in used.items() if p!=2 and p not in powers}
    expected[3]=max(13,expected.get(3,0))
    assert expected==missing
    floor=max(max(row)+1,limit+1)
    variables=[(2,2**max(1,used[2]+r-1))]
    variables.extend((p,first_power(p,p**e,floor)) for p,e in missing.items())
    free=r-len(missing)
    assert free<=1
    if free:
        variables.append((None,floor))
    totals=[]

    def smooth(lo,hi):
        # A free prime power is coprime to its shift. Every odd factor
        # of the shift must come from an old or a required base.
        values=[1]
        for p,e in powers.items():
            remaining=e-used[p]
            if remaining:
                growth=[1]
                for _ in range(remaining):
                    if growth[-1]*p>hi+1:
                        break
                    growth.append(growth[-1]*p)
                values=[v*g for g in growth for v in values if v*g<=hi+1]
        for p in [2,*missing]:
            extra=[]
            for v in values:
                val=v*p
                while val<=hi+1:
                    extra.append(val)
                    val*=p
            values.extend(extra)
        return (v-1 for v in values if v%2==0 and lo<=v-1<=hi)

    def visit(P,D,vs,chosen):
        gap=2*D-P
        if gap<=0:
            return
        if len(vs)==2:
            stats['terminal']+=1
            (p,lo),(q,ylow)=sorted(vs,key=lambda v:-(v[0] or 0))
            assert p is not None
            cap=(P+2*D*P)//gap
            if gap*ylow>P:
                cap=min(cap,P*(ylow+1)//(gap*ylow-P))
            x=first_power(p,lo,P//gap+1)
            while x<=cap:
                y,rem=divmod(P*(x+1),gap*x-P)
                if not rem and y>=ylow and is_power(y,q):
                    totals.append([*chosen,(p,x),(q,y)])
                x*=p
            return

        def possible(x):
            vals=[first_power(p,lo,x) for p,lo in vs]
            return P*prod(v+1 for v in vals)>=2*D*prod(vals)

        lo=min(v for _,v in vs)
        if not possible(lo):
            return
        hi=lo*2
        while possible(hi):
            hi*=2
        left=lo
        while left+1<hi:
            mid=(left+hi)//2
            if possible(mid):
                left=mid
            else:
                hi=mid
        for index,(p,low) in enumerate(vs):
            if low>left:
                continue
            if p is None:
                options=smooth(low,left)
            else:
                options=[]
                x=low
                while x<=left:
                    options.append(x)
                    x*=p
            for x in options:
                rest=[(b,first_power(b,v,x+1)) for i,(b,v) in enumerate(vs) if i!=index]
                num,den=P*(x+1),D*x
                g=gcd(num,den)
                visit(num//g,den//g,rest,[*chosen,(p,x)])

    P,D=prod(v+1 for v in row),prod(row)
    g=gcd(P,D)
    visit(P//g,D//g,variables,[])
    return totals


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--free',type=int,choices=(0,1),required=True)
    args=cli.parse_args()
    root=Path(__file__).resolve().parent
    with gzip.open(root/'unitary-15-seed.json.gz','rt',encoding='utf-8') as stream:
        source=json.load(stream)
    stats=Counter()
    hits=[]
    for i,z in enumerate(source['frontier']):
        if 15-len(z['row'])-len(z['missing'])!=args.free:
            continue
        stats['intervals']+=1
        out=solve(z['row'],{int(p):e for p,e in z['missing'].items()},source['search_limit'],stats)
        if out:
            hits.append([i,out])
    print(json.dumps(dict(free_bases=args.free,stats=stats,candidates=hits)))
