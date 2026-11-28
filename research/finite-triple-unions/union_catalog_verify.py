"""Exhaustive upper bounds for triple families with distinct disjoint-pair unions."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import hashlib
import gzip
import json
import sys
from union_refine import ResidualSearch

root=Path(__file__).resolve().parent
def masks(n,k):
    return [sum(1<<i for i in c) for c in combinations(range(n),k)]

def check_family(edges):
    assert len(set(edges))==len(edges) and all(e.bit_count()==3 for e in edges)
    unions=[a|b for a,b in combinations(edges,2) if not a&b]
    assert len(unions)==len(set(unions))
    return len(unions)

def certify(n,target,prev,high=0):
    v=n-1
    pairs=[(1<<i)|(1<<j) for j in range(1,v) for i in range(j)]
    triples=masks(v,3)
    idx={t:i for i,t in enumerate(triples)}
    full=(1<<len(triples))-1
    catalog=root/f"graph{v}.g6"
    degrees=Counter()
    lines=0
    # Each link edge is indexed according to the official graph6 bit order.
    five=[[(i,idx[s^p]) for i,p in enumerate(pairs) if p&s==p] for s in masks(v,5)]
    single=[1<<i for i in range(len(triples))]
    disjoint=[[0 if t&u else 1<<(t|u) for u in triples] for t in triples]
    nodes=0
    advanced=ResidualSearch(triples) if n>=11 else None
    class SwitchSearch(Exception):pass
    def extend(candidates,selected,occupied,k):
        nonlocal nodes
        nodes+=1
        if advanced is not None and nodes-start_nodes==2000:raise SwitchSearch()
        if k==0:return selected
        if candidates.bit_count()<k:return None
        # Greedily cover candidates by conflict cliques. No feasible choice
        # uses more than one member of a class.
        unused=candidates
        for _ in range(k-1):
            if not unused:return None
            group=unused
            while group:
                bit=group & -group; i=bit.bit_length()-1
                unused ^= bit
                group &= conflicts[i] & unused
        # Every solution needs a member of the remaining set.
        while unused:
            bit=unused & -unused; i=bit.bit_length()-1
            unused ^= bit
            candidates ^= bit
            new=0
            for j in selected:new |= disjoint[i][j]
            if new&occupied:continue
            answer=extend(candidates & ~conflicts[i],selected+[i],occupied|new,k-1)
            if answer is not None:return answer
        return None
    if not catalog.exists():catalog=catalog.with_suffix(".g6.gz")
    bit_counts=bytes(i.bit_count() for i in range(64))
    code_counts=bytes([0]*63+list(bit_counts)+[0]*129)
    def choose(a,k):return comb(a,k) if 0<=k<=a else 0
    high_degrees=Counter();skipped=0
    for phase in (["high","minimum"] if high else ["minimum"]):
        lines=0
        with (gzip.open(catalog,"rb") if catalog.suffix==".gz" else catalog.open("rb")) as collection:
            for raw in collection:
                line=raw.rstrip(b"\r\n")
                assert line[0]==v+63
                m=sum(line[1:].translate(code_counts));lines+=1
                if phase=="high":
                    if m<high:continue
                elif not target-prev<=m<=3*target//n:continue
                digits=[x-63 for x in line[1:]]
                link=[bool(digits[i//6] & (32>>(i%6))) for i in range(len(pairs))]
                assert sum(link)==m
                if phase=="minimum":
                    degrees[m]+=1
                    if high:
                        active=[p for p,on in zip(pairs,link) if on]
                        h=max(sum(bool(p & (1<<x)) for p in active) for x in range(v))
                        s=v-1-h
                        # An external triple avoiding both pivots has i neighbors
                        # of the second pivot. Each remaining pair can be extended
                        # by at most one such neighbor, or two unions would agree.
                        cap=choose(s,3)+sum(min(choose(h,i)*choose(s,3-i),
                            choose(h,i-1)*choose(s,3-i)//i) for i in range(1,4))
                        if h+target-m-cap>=high:
                            skipped+=1;continue
                else:high_degrees[m]+=1
                conflicts=[0]*len(triples)
                for f in five:
                    complement=[t for p,t in f if link[p]]
                    mask=sum(single[t] for t in complement)
                    for t in complement:conflicts[t] |= mask ^ single[t]
                start_nodes=nodes
                try:result=extend(full,[],0,target-m)
                except SwitchSearch:result=advanced.solve(conflicts,full,target-m)
                if result is not None:
                    edges=[p|(1<<v) for p,yes in zip(pairs,link) if yes]+[triples[i] for i in result]
                    check_family(edges)
                    raise ValueError(f"target attainable: {edges}")
        assert lines=={6:156,7:1044,8:12346,9:274668,10:12005168}[v]
        if high:print(n,phase,"finished",dict(high_degrees) if phase=="high" else skipped,flush=True)
    star=[x|1 for x in masks(n,2) if not x&1]
    matching=[7<<i for i in range(1,n-2,3)]
    witness=star+matching
    assert len(witness)==target-1
    return dict(vertices=n,maximum=target-1,forcing_threshold=target,previous_bound=prev,
                catalog_sha256=hashlib.sha256(catalog.read_bytes()).hexdigest(),
                catalog_lines=lines,checked_by_degree=dict(sorted(degrees.items())),
                high_cutoff=high,high_checked=dict(sorted(high_degrees.items())),minimum_skipped=skipped,
                search_nodes=nodes,refined_nodes=(advanced.calls if advanced else 0),
                witness_masks=witness,distinct_unions=check_family(witness))

if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        target,prev={7:(18,11),8:(24,17),9:(31,23),10:(40,30),11:(49,39)}[n]
        result=certify(n,target,prev,34 if n==11 else 0)
        (root/f"union-{n}-certificate.json").write_text(json.dumps(result,indent=2)+"\n")
        print(n,result['maximum'],result['checked_by_degree'],result['search_nodes'],flush=True)
