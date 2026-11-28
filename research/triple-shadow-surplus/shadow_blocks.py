"""Independently enumerate six-point unions in decorated cones over small graphs."""
from itertools import combinations
from math import comb
from pathlib import Path
import json

root=Path(__file__).resolve().parent

def decorated(edges):
    vertices={x for edge in edges for x in edge}
    center=max(vertices,default=0)+1
    skeleton=set(edges)|{(x,center) for x in vertices}
    triples=[(a,b,center) for a,b in edges]
    fresh=center+1
    for a,b in sorted(skeleton):
        triples.extend(combinations([a,b,fresh,fresh+1,fresh+2],3))
        fresh+=3
    return [sum(1<<x for x in t) for t in triples]

def inspect(triples):
    seen=set()
    shadow=set()
    for i,a in enumerate(triples):
        bits=a
        while bits:
            bit=bits & -bits
            shadow.add(a^bit)
            bits-=bit
    for i,a in enumerate(triples):
        for b in triples[:i]:
            if a&b: continue
            union=a|b
            if union in seen:
                return len(shadow),False
            seen.add(union)
    return len(shadow),True

def decode(row,n):
    chars=[x-63 for x in row.strip()]
    assert chars[0]==n
    pairs=[(i,j) for j in range(n) for i in range(j)]
    return {edge for k,edge in enumerate(pairs) if chars[1+k//6] & (32>>(k%6))}

def check(n,graphs):
    total=free=0
    highest=0
    for edges in graphs:
        vertices={x for edge in edges for x in edge}
        triangle=any({(a,b),(a,c),(b,c)}<=edges for a,b,c in combinations(sorted(vertices),3))
        H=decorated(edges)
        shadow,avoids=inspect(H)
        s=len(edges)+len(vertices)
        assert len(set(H))==len(H)==10*s+len(edges)
        assert shadow==10*s and avoids==(not triangle)
        total+=1
        if avoids:
            free+=1
            highest=max(highest,len(edges))
    assert highest==n*n//4
    return dict(graphs=total,triangle_free=free,maximum_excess=highest)

def all_labeled(n):
    pairs=list(combinations(range(n),2))
    for m in range(1<<len(pairs)):
        yield {e for i,e in enumerate(pairs) if m>>i&1}

if __name__=='__main__':
    results={'labeled':{},'unlabeled':{}}
    for n in range(2,6):
        results['labeled'][n]=check(n,all_labeled(n))
    for n in (6,7,8):
        with (root/f'graph{n}.g6').open('rb') as rows:
            results['unlabeled'][n]=check(n,(decode(row,n) for row in rows))
    print(json.dumps(results,indent=2))
