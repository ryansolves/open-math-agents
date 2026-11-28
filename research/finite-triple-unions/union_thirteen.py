"""Audit the ten-point extension catalogs, then exclude a thirteen-point family of size 71."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
import gzip
import json
import re

from union_catalog_verify import masks, check_family
from union_extension import extension
from union_twelve import partitions, read_search

root=Path(__file__).resolve().parent

def audit_base(e):
    stem=f"union-base10-e{e}-c20"
    log=(root/(stem+".log")).read_text(encoding="utf-8-sig").splitlines()
    assert re.fullmatch(rf"n=10 threshold={e} catalog=274668 search_nodes=\d+ high_phase=True",log[0])
    audit=json.loads((root/"union-10-orbits.json").read_text())["all_checked"]
    lo=(3*e+9)//10
    assert log[1:-2]==[f"degree {d}: {audit[str(d)]}" for d in range(lo,21)]
    assert log[-2]=="ENUMERATED"
    expected=int(log[-1].removeprefix("BASE_FAMILIES "))
    assert expected>0
    histogram=Counter()
    path=root/(stem+".txt.gz")
    digest=sha256()
    with gzip.open(path,"rb") as stream:
        for raw in stream:
            edges=list(map(int,raw.split()))
            assert len(edges)==e and all(0<t<1024 for t in edges)
            assert max(sum((t>>v)&1 for t in edges) for v in range(10))<=20
            check_family(edges)
            histogram[extension(edges,10)["extra"]]+=1
            digest.update((" ".join(map(str,edges))+"\n").encode("ascii"))
    assert sum(histogram.values())==expected and max(histogram)<42-e
    return dict(edges=e, emitted_families=expected, extension_histogram=dict(sorted(histogram.items())),
                normalized_rows_sha256=digest.hexdigest(), search=log)

def exclusion(n,e,cap,absolute,prior,minimum_center=0,global_deletion=None):
    """Each rule (s,r) says a deletion of size >=s requires a degree >=r."""
    tally=Counter()
    for D in range(max(minimum_center,(3*e+n-1)//n),cap+1):
        upper=min([absolute]+[s-1 for s,r in prior if r>D])
        if global_deletion is not None: upper=min(upper,global_deletion)
        low=max(0,e-upper)
        for other in partitions(3*e-D,n-1,low,D):
            allowed=0
            for i,k in enumerate(other):
                required=max([0]+[r for s,r in prior if e-k>=s])
                if required>D:
                    tally["deletion exceeds cap"]+=1
                    break
                alt=max(other[:i]+other[i+1:])
                allowed+=min(n-2,D-required) if alt<required else n-2
            else:
                assert allowed<2*D,(n,e,cap,D,other)
                tally["center link lacks endpoints"]+=1
    return dict(n=n,excluded=e,cap=cap,degree_profile_counts=dict(tally))

def main():
    base=json.loads((root/"twelve-verification.json").read_text())
    opt=json.loads((root/"shape12-verification.json").read_text())
    assert (base["maximum"],base["forcing_threshold"])==(58,59)
    assert [r["extension"]["total"] for r in opt["shapes"]]==[70,69]
    base_families=[audit_base(e) for e in (31,32)]
    # At size 42 the minimum degree on eleven points is at most 11.
    # Thus a minimum deletion has 31 or 32 triples at cap 20.
    assert 42-3*42//11==31
    extra=read_search(10,33,10,20,"union-max10-e33-c20.log")
    ten=[(33,21),(34,24),(35,28),(36,30),(39,36)]
    # Ten-point thresholds are inherited from the earlier signed certificates.
    profiles=[exclusion(11,44,28,39,ten,minimum_center=21),
              exclusion(11,45,29,39,ten,minimum_center=21)]
    bands=[read_search(11,44,29,32,"union-band11-e44-29-32.log"),
           read_search(11,45,30,34,"union-band11-e45-30-34.log")]
    eleven=[(42,21),(44,33),(45,35),(47,38),(48,45)]
    for size,cap in [(55,20),(56,34),(57,41)]:
        profiles.append(exclusion(12,size,cap,48,eleven))
    twelve=[(55,21),(56,35),(57,42),(58,54)]
    profiles.append(exclusion(13,71,66,58,twelve,global_deletion=57))
    witness=[p|1 for p in masks(13,2) if not p&1]+[7<<i for i in (1,4,7,10)]
    assert len(witness)==70
    record=dict(vertices=13, maximum=70, forcing_threshold=71, witness=witness,
                distinct_unions=check_family(witness), base_families=base_families,
                degree_cap_search=extra, link_searches=bands, profile_checks=profiles)
    (root/"thirteen-verification.json").write_text(json.dumps(record,indent=2)+"\n")
    print([(r["n"],r["excluded"],r["cap"],r["degree_profile_counts"]) for r in profiles])

if __name__=="__main__":
    main()
