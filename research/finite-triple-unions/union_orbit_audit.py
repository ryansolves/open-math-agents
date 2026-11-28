"""Certify completeness of the relevant graph6 classes using Burnside and canonical forms."""
from collections import Counter,defaultdict
from itertools import combinations
from math import factorial,prod
from pathlib import Path
import gzip
import json
import sys

root=Path(__file__).resolve().parent
def partitions(n,start=1):
    if not n:yield ()
    for a in range(start,n+1):
        for rest in partitions(n-a,a):yield (a,)+rest

def orbit_counts(v,maximum):
    count=[0]*(maximum+1)
    for shape in partitions(v):
        perm=[]
        for k in shape:
            left=len(perm);perm.extend(range(left+1,left+k));perm.append(left)
        edges=set(combinations(range(v),2))
        fixed=[1]+[0]*maximum
        while edges:
            e=next(iter(edges));k=0
            while e in edges:
                edges.remove(e);e=tuple(sorted((perm[e[0]],perm[e[1]])));k+=1
            for m in range(maximum,k-1,-1):fixed[m]+=fixed[m-k]
        weight=factorial(v)//prod(k**a*factorial(a) for k,a in Counter(shape).items())
        for m in range(maximum+1):count[m]+=weight*fixed[m]
    assert all(c%factorial(v)==0 for c in count)
    return [c//factorial(v) for c in count]

def canonical(adj):
    # Equitable refinement, followed by exhaustive individualization of
    # unresolved cells. Interchangeable twins give identical continuations.
    def visit(parts):
        while True:
            masks=[sum(1<<x for x in c) for c in parts]
            fresh=[]
            for cell in parts:
                if len(cell)<2:fresh.append(cell);continue
                groups=defaultdict(list)
                for x in cell:
                    groups[tuple((adj[x]&mask).bit_count() for mask in masks)].append(x)
                fresh.extend(groups[key] for key in sorted(groups))
            if len(fresh)==len(parts):break
            parts=fresh
        choices=[(len(c),i) for i,c in enumerate(parts) if len(c)>1]
        if not choices:
            order=[c[0] for c in parts];code=0
            for i,x in enumerate(order):
                for j in range(i):code=(code<<1)|((adj[x]>>order[j])&1)
            return code
        i=min(choices)[1];cell=parts[i]
        reps=[]
        for x in cell:
            if not any(((adj[x]^adj[y]) & ~((1<<x)|(1<<y)))==0 for y in reps):reps.append(x)
        return min(visit(parts[:i]+[[x],[y for y in cell if y!=x]]+parts[i+1:]) for x in reps)
    return visit([list(range(len(adj)))])

def audit(n):
    v=n-1
    threshold,previous={7:(18,11),8:(24,17),9:(31,23),10:(40,30),11:(49,39)}[n]
    lo=threshold-previous;hi=3*threshold//n
    total=v*(v-1)//2
    candidates=set(range(lo,hi+1))
    if n==11:candidates.update(range(28,total+1))
    shape_cut,shape_cap={7:(10,13),8:(14,18),9:(20,24),10:(26,31),11:(30,39)}[n]
    candidates.update(range(threshold-1-previous,3*(threshold-1)//n+1))
    candidates.update(range(shape_cut,shape_cap+1))
    if n==10:
        candidates.update(range(total+1))
    expected=orbit_counts(v,total)
    keys={m:set() for m in sorted(candidates)}
    pairs=[(i,j) for j in range(1,v) for i in range(j)]
    source=root/f"graph{v}.g6"
    data=source.open("rb") if source.exists() else gzip.open(source.with_suffix(".g6.gz"),"rb")
    weight=bytes([0]*63+[i.bit_count() for i in range(64)]+[0]*129)
    for row in data:
        row=row.rstrip(b"\r\n");m=sum(row[1:].translate(weight))
        if m not in candidates:continue
        adj=[0]*v
        for a,(i,j) in enumerate(pairs):
            if (row[1+a//6]-63) & (32>>(a%6)):
                adj[i]|=1<<j;adj[j]|=1<<i
        k=canonical(adj)
        assert k not in keys[m],(n,m,"duplicate isomorphism class")
        keys[m].add(k)
    data.close()
    all_counts={m:len(s) for m,s in keys.items()}
    counts={m:all_counts[m] for m in range(lo,hi+1)}
    assert all(k==expected[m] for m,k in all_counts.items())
    certpath=root/f"union-{n}-certificate.json"
    if certpath.exists():
        cert=json.loads(certpath.read_text())
        assert all(k==cert["checked_by_degree"][str(m)] for m,k in counts.items())
    out={"vertices":n,"link_vertices":v,"counts":counts,"all_checked":all_counts,"total_classes":sum(counts.values()),
         "verification":"Distinct canonical forms match the exact Burnside count at every eligible edge count."}
    (root/f"union-{n}-orbits.json").write_text(json.dumps(out,indent=2)+"\n")
    print(n,counts,flush=True)

if __name__=="__main__":
    for n in map(int,sys.argv[1:]):audit(n)
