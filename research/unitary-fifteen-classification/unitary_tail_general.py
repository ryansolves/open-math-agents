"""Finish the fifteen-component search with exact bounds for the smallest factor."""
import argparse
import gzip
from bisect import bisect_left, bisect_right
from collections import Counter
from itertools import chain
from math import gcd, isqrt, prod
from pathlib import Path
import json
from unitary_tail_seed import factors
from unitary_tail_frontier import first_power, is_power


def sieve(limit):
    flags=bytearray([1])*(limit+1)
    flags[:2]=bytes(2)
    for p in range(2,isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p]=bytes((limit-p*p)//p+1)
    table=[]
    for p in range(5,limit+1,2):
        if flags[p]:
            x=p
            while x<=limit:
                table.append((x,p))
                x*=p
    return sorted(table)


def finish_interval(z, cutoff, table, sieve_max, stats, hits, unexamined, index):
    row=z['row']
    known={}
    need=Counter()
    for x in row:
        (p,e),=factors(x).items()
        known[p]=e
        need.update(factors(x+1))
    start=max(row[-1]+1,cutoff+1)
    # Unfixed odd components initially lie above the earlier search table.
    slots=16-len(row)

    def visit(P,D,k,last,bases,used):
        stats['nodes']+=1
        gap=2*D-P
        if gap<=0:
            return
        if any(used.get(p,0)>e+(p==2) for p,e in bases.items()):
            return
        if 2 in bases and used.get(2,0)+k>bases[2]+1:
            return
        required={p:e for p,e in used.items() if p not in bases and p!=2}
        if 3 not in bases:
            required[3]=max(13,required.get(3,0))
        if 2 not in bases:
            required[2]=max(1,used.get(2,0)+k-2)
        if len(required)>k:
            return
        vs=[(p,first_power(p,p**e,max(last,start if p!=2 else 2))) for p,e in required.items()]
        free=k-len(vs)
        vs.extend([(None,max(last,start))]*free)

        def bounded_unknown(lo,hi):
            if lo>hi:
                return ()
            if hi>sieve_max:
                unexamined.append((index,max(lo,sieve_max+1),hi,k,dict(bases),str(P),str(D),required,last))
            begin=bisect_left(table,(lo,0))
            end=bisect_right(table,(min(hi,sieve_max),sieve_max+1))
            return (table[i] for i in range(begin,end))

        if k==2:
            (p,lo),(q,ylow)=sorted(vs,key=lambda t:-(t[0] or 0))
            if p is None:
                cap=(P+isqrt(2*D*P))//gap
                xs=(x for x,b in bounded_unknown(max(lo,P//gap+1),cap) if b not in bases)
            else:
                cap=(P+2*D*P)//gap
                if gap*ylow>P:
                    cap=min(cap,P*(ylow+1)//(gap*ylow-P))
                x=first_power(p,lo,P//gap+1)
                vals=[]
                while x<=cap:
                    vals.append(x)
                    x*=p
                xs=vals
            for x in xs:
                y,rem=divmod(P*(x+1),gap*x-P)
                if not rem and y>=ylow and is_power(y,q):
                    hits.append((index,bases,(p,x),(q,y)))
            return

        def possible(minimum):
            floors=[first_power(p,v,minimum) for p,v in vs]
            return P*prod(x+1 for x in floors)>=2*D*prod(floors)

        low=min(v for p,v in vs)
        if not possible(low):
            return
        hi=low*2
        while possible(hi):
            hi*=2
        while low+1<hi:
            mid=(low+hi)//2
            if possible(mid):
                low=mid
            else:
                hi=mid
        candidates=[]
        for p,lo in vs:
            if p is not None:
                x=lo
                while x<=low:
                    candidates.append((x,p))
                    x*=p
        def one_free():
            # After this component all the other bases are specified. Its
            # shift can involve only those bases or already selected ones.
            lo=max(start,last)
            if lo>low:
                return
            values=[1]
            for prime in set(bases)|set(required):
                cap=bases[prime]+(prime==2)-used.get(prime,0) if prime in bases else None
                extra=[]
                factor=prime
                expo=1
                while factor<=low+1 and (cap is None or expo<=cap):
                    extra.extend(v*factor for v in values if v*factor<=low+1)
                    factor*=prime
                    expo+=1
                values.extend(extra)
            for shift in values:
                x=shift-1
                if not (lo<=x<=low and x%2):
                    continue
                if x<=sieve_max:
                    idx=bisect_left(table,(x,0))
                    if idx<len(table) and table[idx][0]==x:
                        yield table[idx]
                elif x<=10**12:
                    fac=factors(x)
                    if len(fac)==1:
                        yield x,next(iter(fac))
                else:
                    unexamined.append((index,x,x))
        if free==1:
            options=one_free()
        elif free:
            options=bounded_unknown(max(start,last),low)
        else:
            options=()
        choices=((x,p) for x,p in options if p not in required)
        for x,p in chain(candidates,choices):
            if p in bases:
                continue
            exponent=1
            power=p
            while power<x:
                power*=p
                exponent+=1
            assert power==x
            num,den=P*(x+1),D*x
            g=gcd(num,den)
            nxt=used.copy()
            if x<=10**10:
                nxt.update(factors(x+1))
            visit(num//g,den//g,k-1,x+1,{**bases,p:exponent},nxt)

    P,D=prod(x+1 for x in row),prod(row)
    g=gcd(P,D)
    visit(P//g,D//g,slots,1,known,need)


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--limit',type=int,default=1000000)
    cli.add_argument('--from-index',type=int,default=0)
    cli.add_argument('--until-index',type=int)
    cli.add_argument('--retry',type=Path)
    opt=cli.parse_args()
    root=Path(__file__).resolve().parent
    with gzip.open(root/'unitary-15-seed.json.gz','rt',encoding='utf-8') as stream:
        original=json.load(stream)
    table=sieve(opt.limit)
    redo=None if opt.retry is None else {row[0] for row in json.loads(opt.retry.read_text())['unexamined']}
    stats=Counter()
    hits=[]
    unexamined=[]
    for i,z in enumerate(original['frontier']):
        if i<opt.from_index or (opt.until_index is not None and i>=opt.until_index):
            continue
        if redo is not None and i not in redo:
            continue
        if 15-len(z['row'])-len(z['missing'])<2:
            continue
        stats['intervals']+=1
        finish_interval(z,original['search_limit'],table,opt.limit,stats,hits,unexamined,i)
    print(json.dumps(dict(sieve=opt.limit,stats=stats,candidates=hits,unexamined=unexamined)))
