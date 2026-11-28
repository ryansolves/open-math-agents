"""Search for 81 occupied positions in [1,140], tracking saturated mod-5 fibers."""
from itertools import combinations
import json
import shutil
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent
tool = shutil.which("cadical") or root / "lean-4.33.1-windows/bin/cadical.exe"


def run(saturated, bound, timeout, pin):
    clauses = []
    count = 140
    def alloc():
        nonlocal count
        count += 1
        return count

    # Threshold gates compute exact prefix cardinalities. Sentinels are constants.
    def emit(*lits):
        if not any(v is True for v in lits):
            clauses.append([v for v in lits if v is not False])

    def neg(v):
        return not v if type(v) is bool else -v

    def atleast(xs, m):
        prev = [True] + [False] * m
        for i,x in enumerate(xs):
            nxt = [True]
            for j in range(1,m+1):
                if j>i+1:
                    nxt.append(False)
                    continue
                z=alloc()
                same,low=prev[j],prev[j-1]
                emit(neg(same),z)
                emit(neg(low),-x,z)
                emit(-z,same,low)
                emit(-z,same,x)
                nxt.append(z)
            prev=nxt
        emit(prev[m])

    for d in range(1,35):
        for a in range(1,141-4*d):
            clauses.append([-(a+j*d) for j in range(5)])
    masks=[230309359,249372143,256355823,258721263,259669359,259743279,
           249126647,249372407,251104183,259754935,251111863,259769819]
    for r in saturated:
        selectors=[]
        for mask in masks:
            selector=alloc()
            selectors.append(selector)
            for i in range(28):
                v=1+r+5*i
                emit(-selector,v if mask>>i&1 else -v)
        clauses.append(selectors)
        if pin is not None and r==saturated[0]:
            clauses.append([selectors[pin]])
    atleast([v for v in range(1,141) if (v-1)%5 not in saturated], bound-20*len(saturated))
    with TemporaryDirectory() as scratch:
        cnf=Path(scratch)/"five.cnf"
        cnf.write_text(f"p cnf {count} {len(clauses)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in clauses))
        try:
            result=subprocess.run([str(tool),"-q",str(cnf)],capture_output=True,text=True,timeout=timeout)
        except subprocess.TimeoutExpired:
            return "timeout",None
    if result.returncode==20:return "unsat",None
    if result.returncode!=10:raise RuntimeError(result.stderr+result.stdout)
    vals={int(x) for ln in result.stdout.splitlines() if ln.startswith("v ") for x in ln[2:].split()}
    chosen={i for i in range(1,141) if i in vals}
    assert len(chosen)>=bound and not any(all(a+j*d in chosen for j in range(5))
        for d in range(1,35) for a in range(1,141-4*d))
    return "sat",sorted(chosen)


if __name__=="__main__":
    k,timeout=map(int,sys.argv[1:3])
    pin=int(sys.argv[3]) if len(sys.argv)>3 else None
    for group in combinations(range(5),k):
        if tuple(sorted(4-r for r in group))<group:continue
        status,model=run(group,81,timeout,pin)
        print(group,status,flush=True)
        if model:
            receipt=dict(saturated=group,target=81,positions=model)
            (root/"loop-five-81-witness.json").write_text(json.dumps(receipt))
            break
