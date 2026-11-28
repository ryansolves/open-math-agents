"""Replay the finite certificate for all exponents of three at least thirteen."""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
from unitary_tail_seed import search
from unitary_tail_frontier import solve
from unitary_tail_general import finish_interval, sieve
from unitary_tail_powers import calculate


def verify(rebuild,only,start=0,stop=None):
    root=Path(__file__).resolve().parent
    with gzip.open(root/'unitary-15-seed.json.gz','rt',encoding='utf-8') as stream:
        seed=json.load(stream)
    assert seed['odd_components']==15 and seed['minimum_three_exponent']==13
    assert seed['search_limit']==50000 and not seed['candidates']
    if rebuild:
        fresh=search(15,50000,min_three=13)
        fresh['minimum_three_exponent']=13
        # JSON object keys are strings; search uses integer prime bases internally.
        assert json.loads(json.dumps(fresh))==seed
    stats=Counter()
    forced=Counter()
    general=Counter()
    powers=Counter()
    tables={}
    for i,z in enumerate(seed['frontier']):
        if i<start or (stop is not None and i>=stop):
            continue
        if only is not None and i!=only:
            continue
        free=15-len(z['row'])-len(z['missing'])
        stats[f'{free} unspecified bases']+=1
        if free<=1:
            missing={int(p):e for p,e in z['missing'].items()}
            assert not solve(z['row'],missing,50000,forced)
            continue
        limit=5000000 if i==8083 else 2000000
        if limit not in tables:
            tables[limit]=sieve(limit)
        hits=[]
        pending=[]
        finish_interval(z,50000,tables[limit],limit,general,hits,pending,i)
        assert not hits, (i,hits)
        for rec in pending:
            gaps=[]
            calculate(rec,powers,hits,gaps)
            assert not gaps and not hits,(i,gaps,hits)
        stats['out-of-order intervals']+=len(pending)
    assert only is None or sum(stats[k] for k in stats if 'unspecified' in k)==1
    return dict(seed_prefixes=seed['stats']['prefixes'],seed_frontiers=len(seed['frontier']),
                replayed_seed=rebuild,only_index=only,start=start,stop=stop,classes=stats,
                forced_terminal_equations=forced['terminal'],general_nodes=general['nodes'],
                out_of_order_terminal_equations=powers['terminal'],survivors=0,unresolved=0)


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--rebuild-seed',action='store_true')
    cli.add_argument('--only',type=int)
    cli.add_argument('--start',type=int,default=0)
    cli.add_argument('--stop',type=int)
    opts=cli.parse_args()
    print(json.dumps(verify(opts.rebuild_seed,opts.only,opts.start,opts.stop),indent=2))
