using System;
using System.Collections;
using System.Collections.Generic;

// Exact decision search. The link of a vertex of minimum degree is an ordinary
// graph. Once that graph is fixed every forbidden 6-set containing the vertex
// forbids a pair of remaining triples. Other 6-sets are checked while branching.
class DistinctUnionTriples {
    int v, goal, pairCount, m, needed, tcount;
    int[] triples, pairs, selected = new int[64], bitsToIndex, unionIndex;
    ulong[] compatible = new ulong[64], disjoint = new ulong[64];
    uint[,] pairUnion = new uint[64,64];
    int[][] maps;
    BitArray seen;
    long linkCount, nodes;
    bool found;
    static int Count(ulong x) {
        x -= (x >> 1) & 0x5555555555555555UL;
        x=(x&0x3333333333333333UL)+((x>>2)&0x3333333333333333UL);
        return (int)((((x+(x>>4))&0x0f0f0f0f0f0f0f0fUL)*0x0101010101010101UL)>>56);
    }
    static readonly int[] ix = new int[64];
    static int First(ulong x) {return ix[((x & (0UL-x))*0x03f79d71b4cb0a89UL)>>58];}
    static void Permute(int[] a,int i,List<int[]> result) {
        if(i==a.Length){result.Add((int[])a.Clone());return;}
        for(int j=i;j<a.Length;j++){
            int t=a[i];a[i]=a[j];a[j]=t;Permute(a,i+1,result);
            t=a[i];a[i]=a[j];a[j]=t;
        }
    }
    static int[] Subsets(int v,int k) {
        var r=new List<int>();for(int s=0;s<(1<<v);s++)if(Count((ulong)s)==k)r.Add(s);
        return r.ToArray();
    }
    DistinctUnionTriples(int n,int target) {
        v=n-1;goal=target;pairs=Subsets(v,2);triples=Subsets(v,3);
        tcount=triples.Length;pairCount=pairs.Length;
        if(tcount>63 || pairCount>28)throw new ArgumentException();
        bitsToIndex=new int[1<<v];for(int i=0;i<pairCount;i++)bitsToIndex[pairs[i]]=i;
        unionIndex=new int[1<<v];int u=0;
        foreach(int s in Subsets(v,6))unionIndex[s]=u++;
        for(int i=0;i<tcount;i++)for(int j=0;j<tcount;j++)
            if((triples[i]&triples[j])==0) {
                disjoint[i]|=1UL<<j;pairUnion[i,j]=1U<<unionIndex[triples[i]|triples[j]];
            }
        var perm=new List<int[]>();int[] id=new int[v];for(int i=0;i<v;i++)id[i]=i;
        Permute(id,0,perm);maps=new int[perm.Count][];
        for(int k=0;k<maps.Length;k++) {
            var img=new int[pairCount];
            for(int a=0;a<pairCount;a++) {
                int s=pairs[a], mask=0;
                for(int b=0;b<v;b++)if((s&(1<<b))!=0)mask|=1<<perm[k][b];
                img[a]=1<<bitsToIndex[mask];
            }
            maps[k]=img;
        }
        seen=new BitArray(1<<pairCount);
    }
    void MarkOrbit(int link) {
        int[] edges=new int[m];int k=0;for(int a=0;a<pairCount;a++)if((link&(1<<a))!=0)edges[k++]=a;
        foreach(var map in maps) {
            int image=0;for(int a=0;a<m;a++)image|=map[edges[a]];
            seen[image]=true;
        }
    }
    void SetCompatible(int link) {
        var unions=new ulong[tcount];
        // A disjoint pair made from a link edge and an external triple
        // determines a 5-set on v vertices. Store which 5-sets each triple makes.
        var five=Subsets(v,5);var index=new int[1<<v];
        for(int k=0;k<five.Length;k++)index[five[k]]=k;
        for(int i=0;i<tcount;i++)for(int a=0;a<pairCount;a++)
            if((link&(1<<a))!=0 && (pairs[a]&triples[i])==0)
                unions[i]|=1UL<<index[pairs[a]|triples[i]];
        for(int i=0;i<tcount;i++) {
            ulong conn=0;
            for(int j=0;j<tcount;j++)if(i!=j && (unions[i]&unions[j])==0)conn|=1UL<<j;
            compatible[i]=conn;
        }
    }
    bool Search(ulong can,ulong chosen,uint occupied,int depth) {
        nodes++;
        int want=needed-depth;
        if(want==0)return true;
        if(Count(can)<want)return false;
        // Greedy proper coloring of the compatibility graph bounds clique size.
        ulong uncolored=can;int colors=0;ulong lastClass=0;
        while(uncolored!=0) {
            colors++;
            ulong avail=uncolored, group=0;
            while(avail!=0) {
                int i=First(avail);ulong b=1UL<<i;uncolored &= ~b;group|=b;
                avail &= ~b & ~compatible[i];
            }
            if(colors==want){lastClass=group|uncolored;break;}
        }
        if(lastClass==0)return false;
        while(lastClass!=0) {
            int i=First(lastClass);ulong b=1UL<<i;lastClass &= ~b;can &= ~b;
            uint extra=0;
            for(ulong ds=chosen&disjoint[i];ds!=0;ds &= ds-1)extra|=pairUnion[i,First(ds)];
            if((extra&occupied)!=0)continue;
            selected[depth]=i;
            if(Search(can&compatible[i],chosen|b,occupied|extra,depth+1))return true;
        }
        return false;
    }
    void Links(int next,int remaining,int mask) {
        if(found)return;
        if(remaining==0) {
            if(seen[mask])return;
            MarkOrbit(mask);linkCount++;SetCompatible(mask);
            if(Search((1UL<<tcount)-1,0,0,0)){
                found=true;
                Console.Write("WITNESS masks");
                for(int a=0;a<pairCount;a++)if((mask&(1<<a))!=0)Console.Write(" "+(pairs[a]|(1<<v)));
                for(int d=0;d<needed;d++)Console.Write(" "+triples[selected[d]]);
                Console.WriteLine();
            }
            return;
        }
        for(int a=next;a<=pairCount-remaining;a++)Links(a+1,remaining-1,mask|(1<<a));
    }
    void Run(int previousBound) {
        // Delete a minimum-degree vertex. The residual family avoids repeated
        // unions and has at most the independently established previous bound.
        for(m=Math.Max(0,goal-previousBound);m<=3*goal/(v+1)&&!found;m++) {
            needed=goal-m;long start=linkCount,begin=nodes;Links(0,m,0);
            Console.WriteLine("n={0} target={1} degree={2} linkOrbits={3} nodes={4} witness={5}",v+1,goal,m,linkCount-start,nodes-begin,found);
        }
        Console.WriteLine(found?"EXISTS":"EXCLUDED");
    }
    static void Main(string[] args) {
        for(int i=0;i<64;i++)ix[((1UL<<i)*0x03f79d71b4cb0a89UL)>>58]=i;
        new DistinctUnionTriples(int.Parse(args[0]),int.Parse(args[1])).Run(int.Parse(args[2]));
    }
}
