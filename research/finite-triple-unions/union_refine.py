"""Independent exact residual search that activates pair conflicts as triples are chosen."""
from itertools import combinations

class ResidualSearch:
    def __init__(self,triples):
        self.size=len(triples)
        by_union={}
        for i,j in combinations(range(self.size),2):
            if triples[i]&triples[j]==0:
                by_union.setdefault(triples[i]|triples[j],[]).append((i,j))
        self.forced={}
        for partitions in by_union.values():
            for first,second in combinations(partitions,2):
                a,b=first;c,d=second
                for i,j,x,y in [(a,b,c,d),(c,d,a,b),(a,c,b,d),(b,d,a,c),(a,d,b,c),(b,c,a,d)]:
                    self.forced.setdefault((min(i,j),max(i,j)),[]).append((x,y))
        self.calls=0

    def solve(self,conflicts,eligible,needed):
        def visit(can,chosen,left,forbid):
            self.calls+=1
            if not left:return chosen
            if can.bit_count()<left:return None
            uncolored=can
            # Cover the most constrained vertices first. Branch last on the
            # vertices least constrained by the current conflict graph.
            for _ in range(left-1):
                if not uncolored:return None
                group=uncolored
                while group:
                    bit=group&-group;i=bit.bit_length()-1
                    uncolored ^= bit;group &= forbid[i] & uncolored
            while uncolored:
                bit=uncolored&-uncolored;i=bit.bit_length()-1
                uncolored ^= bit;can ^= bit
                rest=can & ~forbid[i]
                if rest.bit_count()<left-1:continue
                new=forbid.copy()
                for j in chosen:
                    for x,y in self.forced.get((min(i,j),max(i,j)),()):
                        new[x]|=1<<y;new[y]|=1<<x
                out=visit(rest,chosen+[i],left-1,new)
                if out is not None:return out
            return None
        return visit(eligible,[],needed,conflicts)
