"""Check the upper bound of 58 by certified subproblems and degree partitions."""
from collections import Counter
from hashlib import sha256
from math import comb
from pathlib import Path
import json
import re

from union_catalog_verify import check_family, masks

root = Path(__file__).resolve().parent


def read_search(n, size, low, high, filename):
    log = (root / filename).read_text(encoding="utf-8-sig").strip().splitlines()
    count = {10: 274668, 11: 12005168}[n]
    header = re.fullmatch(
        rf"n={n} threshold={size} catalog={count} search_nodes=(\d+) high_phase=True", log[0])
    assert header and log[-1] == "EXCLUDED"
    classes = {}
    for line in log[1:-1]:
        match = re.fullmatch(r"degree (\d+): (\d+)", line)
        assert match
        degree, number = map(int, match.groups())
        assert degree not in classes
        classes[degree] = number
    audit = json.loads((root / f"union-{n}-orbits.json").read_text())
    assert sorted(classes) == list(range(low, high+1))
    assert all(audit["all_checked"][str(d)] == c for d, c in classes.items())
    return dict(vertices=n, size=size, first=low, last=high, log=log,
                verified_classes=sum(classes.values()), nodes=int(header.group(1)))


def partitions(total, slots, low, cap):
    if slots == 0:
        if total == 0:
            yield ()
        return
    for d in range(max(low, total-(slots-1)*cap), min(cap, total//slots)+1):
        for rest in partitions(total-d, slots-1, d, cap):
            yield (d,) + rest


def main():
    ten = [(36,29), (35,21), (35,27), (34,18), (34,23), (33,15)]
    searches = [read_search(10, e, (3*e+9)//10, d, f"union-max10-e{e}-c{d}.log")
                for e,d in ten]
    bounds = {d: e-1 for e,d in ten}
    capped = []
    for size, cap, band in [(47,29,(30,37)), (46,27,(28,34)), (45,23,None)]:
        degree = cap
        steps = []
        while True:
            upper = min(u for d,u in bounds.items() if d >= degree)
            minimum = size - upper
            steps.append(dict(max_degree=degree, deletion_upper=upper, minimum_degree=minimum))
            if 11*minimum > 3*size:
                break
            new_cap = 3*size-10*minimum
            assert new_cap < degree
            degree = new_cap
        final_cap = cap
        if band:
            start, final_cap = band
            assert start == cap+1
            searches.append(read_search(11,size,start,final_cap,
                            f"union-band11-e{size}-{start}-{final_cap}.log"))
        capped.append(dict(excluded=size, cap=final_cap, steps=steps))

    # With no saturated deletion every degree is at least 12. For each
    # possible profile, test all eleven codegree restrictions at a center.
    reasons = Counter()
    for seq in partitions(3*59,12,12,45):
        D = seq[-1]
        allowed_sum = 0
        for j,dy in enumerate(seq[:-1]):
            surviving = 59-dy
            required = max((r["cap"]+1 for r in capped if surviving >= r["excluded"]),default=0)
            if max(seq[:j]+seq[j+1:]) < required:
                reasons["some deletion exceeds its degree-capped bound"] += 1
                break
            other = seq[:j]+seq[j+1:-1]
            # A link is a simple graph on eleven vertices, so its degree
            # at y is at most ten. If only x can reach the required residual
            # degree, deleting y consumes at most D-required edges at x.
            allowed_sum += min(10, D-required) if max(other) < required else 10
        else:
            assert allowed_sum < 2*D, (seq, allowed_sum)
            reasons["incident link cannot have enough endpoints"] += 1
    assert sum(reasons.values()) > 0
    parent = json.loads((root/"classification.json" if (root/"classification.json").exists()
                         else root/"union-classification.json").read_text())[-1]
    assert (parent["vertices"], parent["maximum"], parent["isomorphism_types"]) == (11,48,1)
    from union_extension import extension
    ext = extension(parent["examples"][0]["edges"],11)
    assert ext["total"] == 58
    witness = [1|p for p in masks(12,2) if not p&1]+[7<<i for i in (1,4,7)]
    assert len(witness) == 58
    result = dict(vertices=12, maximum=58, forcing_threshold=59, witness=witness,
                  distinct_unions=check_family(witness), saturated_extension=ext,
                  small_searches=searches, eleven_vertex_bounds=capped,
                  degree_profile_exclusions=dict(reasons),
                  graph_hashes={f:sha256((root/f).read_bytes()).hexdigest()
                                for f in ("graph9.g6","graph10.g6.gz")})
    (root/"twelve-verification.json").write_text(json.dumps(result,indent=2)+"\n")
    print(dict(maximum=58, threshold=59, profiles=sum(reasons.values()), reasons=dict(reasons)))


if __name__ == "__main__":
    main()
