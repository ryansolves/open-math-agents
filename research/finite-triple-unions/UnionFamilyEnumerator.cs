using System;
using System.IO;
using System.IO.Compression;
using System.Collections.Generic;

// Independent graph6 verifier. A repeated union is detected as soon as its
// second partition is formed. Every retained vertex must also reach the
// minimum degree chosen at the deleted vertex.
class UnionFamilyEnumerator {
    struct Bits {
        public ulong lo,hi;
        public bool Any {get{return (lo|hi)!=0;}}
        public int Pop(){return Count(lo)+Count(hi);}
        public int First(){return lo!=0?Index(lo):64+Index(hi);}
        public void Set(int i){if(i<64)lo|=1UL<<i;else hi|=1UL<<(i-64);}
        public void Cut(int i){if(i<64)lo&=~(1UL<<i);else hi&=~(1UL<<(i-64));}
        public static Bits operator &(Bits a,Bits b){return new Bits{lo=a.lo&b.lo,hi=a.hi&b.hi};}
        public static Bits operator |(Bits a,Bits b){return new Bits{lo=a.lo|b.lo,hi=a.hi|b.hi};}
        public static Bits operator ~(Bits a){return new Bits{lo=~a.lo,hi=~a.hi};}
    }
    static int Count(ulong x) {
        x-=(x>>1)&0x5555555555555555UL;
        x=(x&0x3333333333333333UL)+((x>>2)&0x3333333333333333UL);
        return (int)((((x+(x>>4))&0x0f0f0f0f0f0f0f0fUL)*0x0101010101010101UL)>>56);
    }
    static readonly int[] table=new int[64];
    static int Index(ulong x){return table[((x&(0UL-x))*0x03f79d71b4cb0a89UL)>>58];}
    StreamWriter output; int[] currentLink; long families;
    int v,target,prev,m,minRequired,maxAllowed;int[] triples,edges,degree,chosen;int[][] vertices;
    Bits[] ok,through;Bits all;
    bool[] occupied;int[,] union;long nodes;
    UnionFamilyEnumerator(int n,int target,int prev){
        this.v=n-1;this.target=target;this.prev=prev;
        var ts=new List<int>();var es=new List<int>();
        for(int j=0;j<v;j++)for(int i=0;i<j;i++)es.Add((1<<i)|(1<<j));
        for(int a=0;a<1<<v;a++)if(Count((ulong)a)==3)ts.Add(a);
        triples=ts.ToArray();edges=es.ToArray();if(triples.Length>128)throw new ArgumentException();
        degree=new int[v];through=new Bits[v];chosen=new int[triples.Length];
        ok=new Bits[triples.Length];occupied=new bool[1<<v];union=new int[triples.Length,triples.Length];
        vertices=new int[triples.Length][];
        for(int i=0;i<triples.Length;i++){
            all.Set(i);var vs=new List<int>();
            for(int x=0;x<v;x++)if((triples[i]&(1<<x))!=0){through[x].Set(i);vs.Add(x);}
            vertices[i]=vs.ToArray();
            for(int j=0;j<i;j++)if((triples[i]&triples[j])==0)
                union[i,j]=union[j,i]=triples[i]|triples[j];
        }
    }
    bool Search(Bits candidates,int depth){
        nodes++;int left=target-m-depth;
        for(int x=0;x<v;x++){
            if(degree[x]>maxAllowed)return false;
            if(degree[x]==maxAllowed)candidates=candidates&~through[x];
        }
        for(int x=0;x<v;x++)if(degree[x]+Math.Min(left,(candidates&through[x]).Pop())<minRequired)return false;
        if(left==0){
            var family=new int[target];
            for(int j=0;j<m;j++)family[j]=currentLink[j]|(1<<v);
            for(int j=0;j<depth;j++)family[m+j]=triples[chosen[j]];
            output.WriteLine(string.Join(" ",family));
            families++;
            return false;
        }
        if(candidates.Pop()<left)return false;
        Bits uncolored=candidates;
        for(int c=1;c<left;c++){
            if(!uncolored.Any)return false;
            Bits group=uncolored;
            while(group.Any){int i=group.First();uncolored.Cut(i);group=group&uncolored&~ok[i];}
        }
        while(uncolored.Any){
            int i=uncolored.First();uncolored.Cut(i);candidates.Cut(i);
            bool valid=true;
            for(int j=0;j<depth;j++)if(occupied[union[i,chosen[j]]]){valid=false;break;}
            if(!valid)continue;
            for(int j=0;j<depth;j++){int u=union[i,chosen[j]];if(u!=0)occupied[u]=true;}
            chosen[depth]=i;foreach(int x in vertices[i])degree[x]++;
            if(Search(candidates&ok[i],depth+1))return true;
            foreach(int x in vertices[i])degree[x]--;
            for(int j=0;j<depth;j++){int u=union[i,chosen[j]];if(u!=0)occupied[u]=false;}
        }
        return false;
    }
    static int Choose(int n,int k){
        if(k<0||k>n)return 0;
        int res=1;for(int i=0;i<k;i++)res=res*(n-i)/(i+1);return res;
    }
    void Run(string file,int cutoff,bool highPhase,int degreeCap,bool maxPivot=false){
        maxAllowed=degreeCap;
        long[] perDegree=new long[edges.Length+1];long lines=0;
        int[] counts=new int[127];for(int x=63;x<127;x++)counts[x]=Count((ulong)(x-63));
        int[] active=new int[edges.Length];Bits[] used=new Bits[1<<v]; currentLink=active;
        using(var raw=File.OpenRead(file))
        using(var reader=new StreamReader(file.EndsWith(".gz")?(Stream)new GZipStream(raw,CompressionMode.Decompress):raw)){
            string row;
            while((row=reader.ReadLine())!=null){
                if(row[0]-63!=v)throw new InvalidDataException();
                lines++;m=0;for(int k=1;k<row.Length;k++)m+=counts[row[k]];
                if(m>degreeCap || (highPhase ? m<cutoff : m<target-prev||m>3*target/(v+1)))continue;
                maxAllowed=maxPivot?m:degreeCap;
                minRequired=maxPivot?Math.Max(target-prev,3*target-v*m):(highPhase?0:m);
                Array.Clear(degree,0,v);Array.Clear(used,0,used.Length);
                int z=0;
                for(int k=0;k<edges.Length;k++)if(((row[1+k/6]-63)&(32>>(k%6)))!=0){
                    int e=edges[k];active[z++]=e;
                    for(int x=0;x<v;x++)if((e&(1<<x))!=0)degree[x]++;
                }
                if(z!=m)throw new InvalidDataException();
                perDegree[m]++;
                if(!highPhase && cutoff>0){
                    int h=0;foreach(int d in degree)h=Math.Max(h,d);
                    int s=v-1-h,cap=Choose(s,3);
                    for(int i=1;i<=3;i++)cap+=Math.Min(Choose(h,i)*Choose(s,3-i),Choose(h,i-1)*Choose(s,3-i)/i);
                    if(h+target-m-cap>=cutoff)continue;
                }
                for(int i=0;i<triples.Length;i++)for(int j=0;j<m;j++)
                    if((triples[i]&active[j])==0)used[triples[i]|active[j]].Set(i);
                for(int i=0;i<triples.Length;i++){
                    Bits conflicts=new Bits();
                    for(int j=0;j<m;j++)if((triples[i]&active[j])==0)conflicts|=used[triples[i]|active[j]];
                    ok[i]=all&~conflicts;ok[i].Cut(i);
                }
                if(Search(all,0)){
                    var witness=new List<int>();
                    for(int a=0;a<z;a++)witness.Add(active[a]|(1<<v));
                    for(int a=0;a<target-m;a++)witness.Add(triples[chosen[a]]);
                    Console.WriteLine("WITNESS "+string.Join(" ",witness));
                    throw new Exception("Target attained; catalog row "+row);
                }
            }
        }
        Console.WriteLine("n={0} threshold={1} catalog={2} search_nodes={3} high_phase={4}",v+1,target,lines,nodes,highPhase);
        for(int k=0;k<perDegree.Length;k++)if(perDegree[k]>0)Console.WriteLine("degree {0}: {1}",k,perDegree[k]);
        Console.WriteLine("ENUMERATED");
    }
    static void Main(string[] args){
        for(int i=0;i<64;i++)table[((1UL<<i)*0x03f79d71b4cb0a89UL)>>58]=i;
        int cutoff=args.Length>4?int.Parse(args[4]):0,cap=args.Length>5?int.Parse(args[5]):10000;
        var solver=new UnionFamilyEnumerator(int.Parse(args[0]),int.Parse(args[1]),int.Parse(args[2]));
        if(cutoff!=(3*solver.target+solver.v)/(solver.v+1))throw new ArgumentException();
        using(var stream=File.Create(args[6]))
        using(var zipped=new GZipStream(stream,CompressionMode.Compress))
        using(solver.output=new StreamWriter(zipped)){
            solver.Run(args[3],cutoff,true,cap,true);
        }
        Console.WriteLine("BASE_FAMILIES "+solver.families);
    }
}