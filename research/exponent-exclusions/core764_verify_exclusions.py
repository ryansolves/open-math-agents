"""Replay each witness independently, then compute the exact natural density of its sieve."""
from fractions import Fraction as F
from functools import cache
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import json
import re

root=Path(__file__).resolve().parent
proofs=json.loads((root/"core764-obstructions.json").read_text())
def isprime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
def check(d,paths):
    assert d>0 and d%2==1 and len(paths) in (1,2)
    for path in paths:
        previous=None
        for source,q in path:
            assert q>=5 and isprime(q)
            if source=="two": assert previous is None and pow(2,d,q)==q-1
            elif source=="three": assert previous is None and q==41 and (3**4+1)%q==0
            else: assert source==previous and (source+1)%q==0
            previous=q
    if len(paths)==1:
        p,q=paths[0][-1]
        assert isinstance(p,int) and (p+1)%(q*q)==0
    else:
        (p,q),(r,s)=(path[-1] for path in paths)
        assert p!=r and q==s
    return True

@cache
def factors(n):
    return tuple(p for p in range(2,n+1) if n%p==0 and isprime(p))
def minimal(ds):
    out=[]
    for d in sorted(set(ds)):
        if not any(d%x==0 for x in out): out.append(d)
    return tuple(out)
@cache
def surviving(ds):
    if not ds: return F(1)
    if ds[0]==1: return F(0)
    # Separate constraints on disjoint primes by the Chinese remainder theorem.
    components=[]
    for d in ds:
        primes=set(factors(d))
        neighbours=[(ps,vs) for ps,vs in components if ps & primes]
        merged=[d]
        for pair in neighbours:
            components.remove(pair)
            primes.update(pair[0]); merged.extend(pair[1])
        components.append((primes,merged))
    if len(components)>1: return prod(surviving(tuple(sorted(v))) for _,v in components)
    p=max(components[0][0],key=lambda a:sum(d%a==0 for d in ds))
    terms=[]
    for d in ds:
        e=0
        while d%p==0: d//=p;e+=1
        terms.append((d,e))
    maximum=max(e for _,e in terms)
    return sum((F(1,p**e) if e==maximum else F(p-1,p**(e+1))) *
               surviving(minimal(d for d,k in terms if k<=e)) for e in range(maximum+1))

assert all(check(int(d),paths) for d,paths in proofs.items())
# Odd entries in the first step of the accepted upstream reduction PR 10290.
inherited=(25,27,29,33,35,37,39,45,51,55,57,59,63,65,67,69,77,83,85,91,
           95,97,115,119,121,123,131,133,141,143,147,149,155,157)
upstream=root/"loop-764-parent.lean"
if upstream.exists():
    definition=upstream.read_text(encoding="utf-8")
    original=re.search(r"∀ d ∈ \(\{([\d,\s]+)\} : Finset",definition).group(1)
    assert tuple(v for v in map(int,original.split(",")) if v%2)==inherited
old=minimal(inherited)
allnew=minimal(map(int,proofs))
combined=minimal(old+allnew)
for sample in [(15,17,25,27,33),(5,7,9,27),(19,21,33,55)]:
    m=lcm(*sample)
    assert surviving(minimal(sample))==F(sum(all(k%d for d in sample) for k in range(m)),m)
def density(ds):
    left=surviving(ds)
    return {"surviving_fraction":str(left),"excluded_percent":float(100*(1-left))}
out={"certificates":len(proofs),"distinct":len(allnew),"additional_to_inherited":sum(all(d%t for t in old) for d in allnew),
     "inherited_odd_exponents":density(old),"new_sieve_odd_exponents":density(allnew),"combined_odd_exponents":density(combined)}
print(json.dumps(out,indent=2))
(root/"core764-exclusions-verified.json").write_text(json.dumps(out,indent=2)+"\n")
