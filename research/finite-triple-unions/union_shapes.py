"""Realize the equality shapes and count distinct labeled optimizers at each order."""
from itertools import combinations
from math import factorial,comb
from pathlib import Path
import json
import re
from union_catalog_verify import check_family

root=Path(__file__).resolve().parent
def bounded_ten(size,cap):
    path=root/f"union-max10-e{size}-c{cap}.log"
    log=path.read_text(encoding="utf-8-sig")
    assert log.count("EXCLUDED")==1 and "WITNESS" not in log
    assert log.startswith(f"n=10 threshold={size} catalog=274668 ")
    counts={int(k):int(v) for k,v in re.findall(r"^degree (\d+): (\d+)",log,re.M)}
    audit=json.loads((root/"union-10-orbits.json").read_text())["all_checked"]
    assert sorted(counts)==list(range((3*size+9)//10,cap+1))
    assert all(audit[str(k)]==v for k,v in counts.items())
    return dict(size=size,cap=cap,search=log.strip().splitlines())

def shape(n):
    log=(root/f"union-shapes-{n}.log").read_text(encoding="utf-8-sig")
    assert "WITNESS" not in log
    if n==11:
        # The first pass alone excludes degrees 30..39. Two much smaller
        # maximum-pivot checks then eliminate all families of maximum degree ≤29.
        assert log.count("EXCLUDED")>=1
        log=log.split("EXCLUDED",1)[0]+"EXCLUDED\n"
        small=[bounded_ten(36,29),bounded_ten(35,21)]
        min_degree=48-35
        max_degree=3*48-10*min_degree
        assert max_degree<=21 and 8*48>11*34
    else:
        small=[]
        assert log.count("EXCLUDED")==2
    audit=json.loads((root/f"union-{n}-orbits.json").read_text())
    expected=audit["all_checked"]
    cutoff,cap={7:(10,13),8:(14,18),9:(20,24),10:(26,31),11:(30,39)}[n]
    assert cap==comb(n-1,2)-(n-5)
    k,rem=divmod(n-1,3)
    score=comb(n-1,2)+k
    prior={7:11,8:17,9:23,10:30,11:39}[n]
    chunks=log.split("EXCLUDED")
    ranges=[range(cutoff,cap+1)]
    if n!=11:ranges.append(range(score-prior,3*score//n+1))
    for part,interval in zip(chunks,ranges):
        found={int(m):int(c) for m,c in re.findall(r"^degree (\d+): (\d+)",part,re.M)}
        assert list(sorted(found))==list(interval) and all(expected[str(m)]==c for m,c in found.items())
    link={1|(1<<i)|(1<<j) for i,j in combinations(range(1,n),2)}
    blocks={7<<i for i in range(1,n-2,3)}
    edges=link|blocks
    assert len(edges)==score
    witnesses=[{"type":"full star and matching","edges":sorted(edges),
                "disjoint_unions":check_family(list(edges))}]
    base=n*factorial(n-1)//(6**k*factorial(k)*factorial(rem))
    counts=[base]
    if rem==2:
        pair=(1<<(n-2))|(1<<(n-1))
        modified=(edges-{1|pair})|{pair|2}
        assert len(modified)==score
        witnesses.append({"type":"one missing star edge","edges":sorted(modified),
                          "disjoint_unions":check_family(list(modified))})
        counts.append(base*3*k)
    for w in witnesses:
        degrees=[sum(bool(t & (1<<v)) for t in w["edges"]) for v in range(n)]
        assert degrees.count(max(degrees))==1
    return {"vertices":n,"maximum":score,"isomorphism_types":len(counts),"labeled_total":sum(counts),
            "labeled_by_type":counts,"examples":witnesses,"cap":cap,"high_cutoff":cutoff,"search":log.strip().splitlines(),"auxiliary_bounds":small}
if __name__=="__main__":
    import sys
    results=[shape(n) for n in map(int,sys.argv[1:])]
    (root/"union-classification.json").write_text(json.dumps(results,indent=2)+"\n")
    print([(r['vertices'],r['isomorphism_types'],r['labeled_total']) for r in results])
