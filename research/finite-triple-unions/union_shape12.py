"""Verify the finite inputs and the degree obstruction, then realize both shapes."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb, factorial
from pathlib import Path
import json
import re

from union_catalog_verify import masks, check_family
from union_extension import extension
from union_orbit_audit import canonical, orbit_counts
from union_sparse_catalog import unpack
from union_twelve import partitions, read_search

root=Path(__file__).resolve().parent


def dense_band():
    path=root/"dense-11-11.g6"
    known=orbit_counts(11,11)
    unique=[set() for _ in known]
    for row in path.read_bytes().splitlines():
        adj=unpack(row,11)
        complement=[2047 ^ (1<<i) ^ v for i,v in enumerate(adj)]
        missing=sum(a.bit_count() for a in complement)//2
        key=canonical(complement)
        assert key not in unique[missing]
        unique[missing].add(key)
    assert list(map(len,unique))==known
    file=root/"union-band12-e58-44-48.log"
    log=file.read_text(encoding="utf-8-sig").splitlines()
    assert re.fullmatch(rf"n=12 threshold=58 catalog={sum(known)} search_nodes=\d+ high_phase=True",log[0])
    assert log[-1]=="EXCLUDED"
    assert log[1:-1]==[f"degree {d}: {known[55-d]}" for d in range(44,49)]
    return dict(log=log, counts=known, sha256=sha256(path.read_bytes()).hexdigest())


def small_profiles():
    # A 58-triple family of cap at most 43 cannot have a deletion of size 48:
    # its eleven-vertex optimizer would give a center of degree 45.
    upper=[(20,43),(26,44),(34,45),(37,46),(43,47)]
    counts=Counter()
    for D in range(15,44):
        cap=next(u for d,u in upper if D<=d)
        lower=58-cap
        for rest in partitions(174-D,11,lower,D):
            # Any noncentral degree is at most this: the ten other noncentral
            # vertices use at least 10*lower incidences.
            alternate=174-D-10*lower
            missing=0
            for k in rest:
                after=58-k
                required=max((cap+1 for cap,bound in upper[:4] if after>bound),default=0)
                if required>D:
                    counts["deletion cap"]+=1
                    break
                if alternate<required:
                    missing+=max(0,10+required-D)
            else:
                assert missing>2*(55-D), (D,rest,missing)
                counts["missing link endpoints"]+=1
    return dict(counts)


def main():
    base=json.loads((root/"twelve-verification.json").read_text())
    assert base["maximum"]==58 and base["forcing_threshold"]==59
    small=[read_search(10,33,10,20,"union-max10-e33-c20.log"),
           read_search(11,44,12,12,"union-max11-e44-c12.log")]
    # U11(20) ≤43: size 44 forces all eleven degrees to equal twelve.
    assert 44-32==12 and 3*44==11*12
    # U11(26) ≤44: size 45 has minimum degree ≥11 and maximum ≤25.
    # Degrees ≤23 already fail. At D=24,25 the low-degree vertices need
    # more missing endpoints than the entire link has available.
    assert 45-34==11 and 3*45-10*11==25
    for D in [24,25]:
        assert 135-D-9*11 < 24
        assert (D-15)*(33-D)>2*(45-D)
    band=dense_band()
    profiles=small_profiles()
    S={p|1 for p in masks(12,2) if not p&1}
    T={7<<i for i in (1,4,7)}
    pair=3<<10
    first=S|T
    second=(first-{pair|1})|{pair|2}
    full_count=12*factorial(11)//(6**3*factorial(3)*factorial(2))
    results=[]
    for H,labeled in [(first,full_count),(second,9*full_count)]:
        assert len(H)==58
        degrees=[sum((e>>v)&1 for e in H) for v in range(12)]
        assert degrees.count(max(degrees))==1
        results.append(dict(witness=sorted(H), degree_sequence=sorted(degrees), labeled=labeled,
                            distinct_unions=check_family(sorted(H)), extension=extension(sorted(H),12)))
    assert [r["extension"]["total"] for r in results]==[70,69]
    assert sum(r["labeled"] for r in results)==1848000
    lower=[p|1 for p in masks(13,2) if not p&1]+[7<<i for i in (1,4,7,10)]
    assert len(lower)==70 and 13*57//10==74
    out=dict(shapes=results, labeled_total=1848000, small_searches=small,
             dense_band=band, profile_exclusions=profiles,
             thirteen=dict(lower=70,upper=74,witness=lower,distinct_unions=check_family(lower)))
    (root/"shape12-verification.json").write_text(json.dumps(out,indent=2)+"\n")
    print(profiles,[(r["labeled"],r["extension"]["total"]) for r in results])


if __name__=="__main__":
    main()
