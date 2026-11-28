"""Full-support search reserving one factor of three for an unseen prime."""
from collections import Counter
import argparse
import json
from core243_frontier import candidates


def search(bits):
    modulus=1<<bits
    counts=Counter()
    def visit(xs, excluded, opens, left, reserved, low, s, pi):
        while True:
            counts['states']+=1
            if 244*s>=486*pi:
                counts['over']+=1
                return
            e=len(opens)+left
            if low>=5 and ((2**64+1)*244*s*(low+1)**(e+1)
                    < 2**64*486*pi*(low-1)**e*(low-3)):
                counts['under']+=1
                return
            if low>2**130:
                return xs,low
            for p in candidates(opens,left,low):
                if p in excluded or p in xs:
                    continue
                j=0
                z=p+1
                while z%3==0:
                    z//=3
                    j+=1
                eligible=p%3==2 and p%modulus==1
                if reserved and not eligible and j==left:
                    continue
                nxt=tuple(q for q in opens if (p+1)%q)
                if p!=61 and all((q+1)%p for q in xs):
                    nxt+=(p,)
                ans=visit(xs+(p,),excluded,nxt,left-j,reserved and not eligible,p,s*(p+1),pi*p)
                if ans is not None:
                    return ans
                excluded=excluded|{p}
            low=2*low-1
    ans=visit((61,31),frozenset({3}),(),5,True,3,62*32,61*31)
    return dict(bits=bits,counts=dict(counts),unresolved=ans)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('bits',type=int)
    print(json.dumps(search(parser.parse_args().bits),indent=2))
