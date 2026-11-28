"""Construct dense graph6 links by adding a minimum-degree vertex to a sparse complement."""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from pathlib import Path
import gzip
import json
import sys

from union_orbit_audit import canonical, orbit_counts

root=Path(__file__).resolve().parent

def unpack(line,n):
    assert line[0]==63+n
    values=[x-63 for x in line[1:]]
    adj=[0]*n
    for k,(i,j) in enumerate((i,j) for j in range(n) for i in range(j)):
        if values[k//6] & (32>>(k%6)):
            adj[i]|=1<<j
            adj[j]|=1<<i
    return adj

def pack(adj):
    n=len(adj)
    digits=[0]*((comb(n,2)+5)//6)
    for j in range(n):
        for i in range(j):
            k=comb(j,2)+i
            digits[k//6] |= ((adj[j]>>i)&1)<<(5-k%6)
    return bytes([63+n]+[63+x for x in digits])

def generate(n,limit):
    if n==11:
        source=root/"graph10.g6.gz"
    else:
        source=root/f"sparse-{n-1}-{limit}.g6"
    data=gzip.open(source,"rb") if source.suffix==".gz" else source.open("rb")
    seen=defaultdict(set)
    rows=[]
    weight=bytes([0]*63+[i.bit_count() for i in range(64)]+[0]*129)
    for row in data:
        row=row.rstrip(b"\r\n")
        edges=sum(row[1:].translate(weight))
        if edges>limit:continue
        old=unpack(row,n-1)
        deg=[x.bit_count() for x in old]
        for d in range(min(limit-edges,2*limit//n,n-1)+1):
            if d*n>2*(edges+d) or min(deg)<d-1:continue
            must={j for j,z in enumerate(deg) if z<d}
            if len(must)>d:continue
            for extra in combinations([j for j in range(n-1) if j not in must],d-len(must)):
                linked=must.union(extra)
                adj=old+[sum(1<<j for j in linked)]
                for j in linked:adj[j]|=1<<(n-1)
                key=canonical(adj)
                if key in seen[edges+d]:continue
                seen[edges+d].add(key)
                rows.append((edges+d,pack(adj)))
    data.close()
    expected=orbit_counts(n,limit)
    assert [len(seen[e]) for e in range(limit+1)]==expected
    rows.sort()
    sparse=root/f"sparse-{n}-{limit}.g6"
    dense=root/f"dense-{n}-{limit}.g6"
    with sparse.open("wb") as a, dense.open("wb") as b:
        for _,row in rows:
            a.write(row+b"\n")
            adj=unpack(row,n)
            full=(1<<n)-1
            b.write(pack([full ^ (1<<j) ^ x for j,x in enumerate(adj)])+b"\n")
    print(n,limit,expected,flush=True)

if __name__=="__main__":
    generate(*map(int,sys.argv[1:]))
