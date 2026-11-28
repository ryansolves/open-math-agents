"""Exact sorted-component search for the repeated-3 branch of Erdos 1052.

Runs with the Python standard library. Unresolved frontiers are reported.
"""
from bisect import bisect_left
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, prod
import argparse
import json


@lru_cache(None)
def factors(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            n //= p
            result[p] = result.get(p, 0) + 1
        p = 3 if p == 2 else p + 2
    if n > 1:
        result[n] = 1
    return result


def search(count, limit, min_a=1, large=1, fixed_three=None, min_three=2):
    if fixed_three is not None and fixed_three < 2:
        raise ValueError("the fixed exponent of three must be at least two")
    if min_three < 2 or (fixed_three is not None and fixed_three < min_three):
        raise ValueError("inconsistent exponent bounds for three")
    slots = count - int(fixed_three is not None)
    stats = Counter()
    frontier = []
    candidates = []
    def finish(row,P,D,amin,missing):
        stats["final_equations"]+=1
        gap = 2*D-P
        if gap<=0:
            return
        amax = ((P+2*D*P)//gap).bit_length()-1
        for a in range(amin,amax+1):
            u=1<<a
            den=gap*u-P
            if den<=0:
                continue
            q,rem=divmod(P*(u+1),den)
            if rem or q<large or q<=(row[-1] if row else 1) or q%2==0:
                continue
            if len(missing)>1:
                continue
            if missing:
                p,e=next(iter(missing.items()))
                if q%(p**e):
                    continue
                residual=q
                while residual%p==0:
                    residual//=p
                if residual!=1:
                    continue
            candidates.append(dict(a=a,row=[*row,q]))
    prime = bytearray([1])*(limit+1)
    prime[:2]=bytes(2)
    for p in range(2,isqrt(limit)+1):
        if prime[p]:
            prime[p*p::p]=bytes((limit-p*p)//p+1)
    table=[]
    for p in range(3,limit+1,2):
        if prime[p]:
            x=p
            while x<=limit:
                if x!=3:
                    table.append((x,p))
                x*=p
    table.sort()
    def visit(row, P, D, powers, need):
        stats["prefixes"] += 1
        left = slots - len(row)
        gap = 2*D-P
        if gap <= 0:
            return
        last = row[-1] if row else 1
        for p,e in powers.items():
            if e < need.get(p, 0):
                return
        missing = {p:e for p,e in need.items() if p != 2 and p not in powers}
        if 3 not in powers:
            missing[3] = max(min_three, missing.get(3, 0))
        if len(missing)>left:
            return
        amin = max(min_a, need.get(2,0)+left-1,(P//gap).bit_length())
        if left == 1:
            # (gap*2^a-P)(gap*Q-P) = 2*D*P; Q is the last odd component.
            finish(row,P,D,amin,missing)
            return
        u = 1<<amin
        def can_reach(q):
            # An optional external lower bound on the largest component.
            floors = []
            for p,e in missing.items():
                power = p**e
                while power<q:
                    power *= p
                floors.append(power)
            excluded=set(powers)|set(missing)
            i=bisect_left(table,(q,0))
            while len(floors)<left and i<len(table):
                x,p=table[i]
                i+=1
                if p not in excluded:
                    floors.append(x)
                    excluded.add(p)
            x=max(q,limit+1)
            while len(floors)<left:
                floors.append(x)
                x+=1
            floors.sort()
            floors[-1]=max(floors[-1],large)
            return P*(u+1)*prod(x+1 for x in floors) >= 2*D*u*prod(floors)
        low=last+1
        if not can_reach(low):
            return
        high=low
        if left==2 and missing:
            while can_reach(high):
                high*=2
            # The smaller of the last two components lies below high. It may
            # be a power of a forced prime, or the other, as-yet-unknown base.
            def try_value(x, remaining):
                if last<x<high and x%2:
                    finish(row+[x],P*(x+1),D*x,amin,remaining)
            for p,e in missing.items():
                x=p**e
                while x<high:
                    try_value(x,{r:v for r,v in missing.items() if r!=p})
                    x*=p
            if len(missing)==1:
                p=next(iter(missing))
                # If x has a new base, x+1 divides 2^(a+1) times the odd
                # part of n. Its odd factors other than p must fit the
                # fixed components after subtracting the already used supply.
                divs=[1]
                for b,e in powers.items():
                    divs=[d*b**j for d in divs for j in range(e-need.get(b,0)+1) if d*b**j<=high]
                for d in divs:
                    v=d
                    while v<=high:
                        z=2*v
                        while z<=high:
                            try_value(z-1,missing)
                            z*=2
                        v*=p
            return
        if len(missing)==left:
            # No new prime base can fit. Try the powers of each forced
            # prime directly, including powers beyond the sieve boundary.
            choices=[]
            for p,e in missing.items():
                value=p**e
                while value<=last:
                    value*=p
                while can_reach(value):
                    choices.append((value,p))
                    value*=p
        else:
            while high<=limit and can_reach(high):
                high*=2
            high=min(high,limit+1)
            if can_reach(high):
                stats["unresolved"]+=1
                outer=high
                while can_reach(outer):
                    outer*=2
                frontier.append(dict(row=row,missing=missing,ceiling=outer))
            while low<high:
                mid=(low+high)//2
                if can_reach(mid):
                    low=mid+1
                else:
                    high=mid
            start=bisect_left(table,(last+1,0))
            end=bisect_left(table,(low,0))
            choices=(table[i] for i in range(start,end))
        for q,p in choices:
            e=1
            v=q//p
            while v>1:
                e+=1
                v//=p
            if p in powers or (p==3 and e<2) or e<missing.get(p,0):
                continue
            if len(missing)==left and p not in missing:
                continue
            newneed = need.copy()
            newneed.update(factors(q+1))
            numerator, denominator=P*(q+1),D*q
            g=gcd(numerator,denominator)
            visit(row+[q],numerator//g,denominator//g,{**powers,p:e},newneed)
    if fixed_three is None:
        visit([],1,1,{},Counter())
    else:
        power = 3**fixed_three
        visit([],power+1,power,{3:fixed_three},Counter(factors(power+1)))
    result = dict(odd_components=count,search_limit=limit,stats=stats,frontier=frontier,candidates=candidates)
    if fixed_three is not None:
        result["fixed_three_exponent"] = fixed_three
    if min_three != 2:
        result["minimum_three_exponent"] = min_three
    return result


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("count",type=int)
    cli.add_argument("--limit",type=int,default=50000)
    cli.add_argument("--three",type=int)
    args=cli.parse_args()
    print(json.dumps(search(args.count,args.limit,fixed_three=args.three)))
