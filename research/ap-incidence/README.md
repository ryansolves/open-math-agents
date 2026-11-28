# Progressions through a point: the sharp multiplicity at length 13

**Result.** Among all finite integer intervals, the largest number of points that belong to the same number of 13-term arithmetic progressions is **38**. Appendix A of Ahmed, Dybizbański and Snevily gives the computed value 36. On the interval from 1 through 52,012, exactly 38 points each lie in 37,711 progressions. This is the first interval length where the bound 36 fails.

For odd progression lengths 3, 5, 7, 9 and 11, we also certify the paper's values 4, 8, 14, 20 and 26 for intervals of every length. The paper's general Conjecture 2 proposes the upper bound $k^2$ and is consistent with our correction. The paired-position formula and the earlier proof of Conjectures 1 and 2 are due to the sources below. We use the formula to obtain sharp constants and least periods. [Original paper, Section 2 and Appendix A](https://doi.org/10.37236/3007) · [Earlier team proof and Lean counting bijection](https://github.com/asher-lanzone/open-math-agents/tree/a17086301ab33afee9c425c8db7ebf2ee3f9cd05/research/ap-point-degrees)

## Counting slots

Use coordinates $0,\ldots,N$, so the paper's interval length is $n=N+1$. Count progressions in increasing order, with positive integer difference. Put $m=k-1$. A progression containing $x$ in slot $j$, numbered from zero, has at most $\min(x/j,(N-x)/(m-j))$ as its difference. At an endpoint slot, omit the term with zero denominator. The floor gives the exact number of possibilities.

For $k=2h+1$ consider $0\le x\le N/2$. The middle slot contributes $\lfloor x/h\rfloor$. For each $0\le j<h$ put $b=2h-j$ and pair slots $j,b$. Slot $b$ contributes $\lfloor x/b\rfloor$. Slot $j$ contributes the smaller of $\lfloor x/j\rfloor$ and $\lfloor(N-x)/b\rfloor$, with only the latter present when $j=0$.

## A finite upper bound valid for every interval

Let $L=\operatorname{lcm}(1,\ldots,2h)$ and define

$$ B_N(x)=\lfloor x/h\rfloor-\sum_{b=h+1}^{2h}{\bf1}_{x\bmod b>N\bmod b}. $$

The actual point degree $c_N(x)$ on the left half equals $B_N(x)$ plus a constant depending on $N$, minus

$$ D_N(x)=\sum_{j=1}^{h-1}\max\{0,\lfloor(N-x)/(2h-j)\rfloor-\lfloor x/j\rfloor\}. $$

Indeed, $\lfloor x/b\rfloor+\lfloor(N-x)/b\rfloor$ equals $\lfloor N/b\rfloor$ minus the displayed indicator. Each term of $D_N$ is nonincreasing. Along an increasing list of points having equal degree, the values of $B_N$ therefore form a weakly decreasing subsequence.

The sum of indicators lies between zero and $h$. If $y-x\ge h(h+1)$ then $B_N(y)>B_N(x)$. Thus such a subsequence spans at most $W=h(h+1)-1$. Moreover $B_N(x+L)=B_N(x)+L/h$ and only $N\bmod L$ matters. Translate the start of the subsequence into $0,\ldots,L-1$. It now lies within $0,\ldots,L+W-1$. Reflection gives at most twice the maximum subsequence length on this finite domain for the full interval.

The checker considers every residue of $N$ modulo $L$. In increasing order of $x$, it stores for each height the longest weakly decreasing subsequence ending there. A new point of height $v$ extends the best record at any height at least $v$, or starts a new record. No earlier height exceeds $\lfloor x/h\rfloor$. Thus each update examines at most $h+1$ entries. These integer operations give the following bounds.

| $k$ | $L$ | Maximum weakly decreasing length | All-interval upper bound | Attained multiplicity |
|---:|---:|---:|---:|---:|
| 3 | 2 | 2 | 4 | 4 |
| 5 | 12 | 4 | 8 | 8 |
| 7 | 60 | 7 | 14 | 14 |
| 9 | 840 | 10 | 20 | 20 |
| 11 | 2520 | 13 | 26 | 26 |
| 13 | 27720 | 19 | 38 | 38 |

At length 13 the 19 left-hand sites witnessing the last equality, in zero-based coordinates on $[0,52011]$, are the integers in the three ranges $22440$–$22443$, $22450$–$22462$, and $22468$–$22469$. Reflect them about the midpoint to obtain the other 19. Substituting into the slot formula gives 37,711 at every site. The Lean file proves that at least 38 sites have this degree using the cardinality of the set of actual progressions. The all-interval upper bound comes from the finite subsequence proof above.

To verify the earliest failure, consider the largest left-hand site of a putative family of more than 36 equal-degree points. At least 19 lie in the left half, even if one is the midpoint. In the table for its residue the subsequence ending at this site's residue must reach 19. Scanning endpoints $W,\ldots,L+W-1$ covers each residue once with enough preceding positions. Only four ordered pairs of residues (interval endpoint and site) qualify for $k=13$. The checker tests their lifts to actual intervals up to the exhibited counterexample and counts equal degrees within the preceding $W$ positions, then reflects, counting a midpoint only once. The first violation occurs at $N=52011$.

## Least additive periods of the maximum degree

Write $M_k(n)$ for the maximum point degree in an interval of length $n$. For odd $k$, every left-half maximizer can be sought within $W$ of $\lfloor N/2\rfloor$: a site farther away has strictly smaller degree by the comparison above. When $N\ge 2h(W+1)$, this band lies in $x\ge (h-1)N/(2h)$. Throughout it $D_N(x)=0$. Translating $N$ by $2L$ and $x$ by $L$ therefore adds exactly

$$ L/h+2\sum_{b=h+1}^{2h} L/b $$

to each candidate degree. The band translates bijectively, giving a period bound independent of any observations. The least additive period is the least period of the first differences. It divides $2L$: the shifts preserving a cyclic word form a subgroup of the cyclic group. The checker tests those divisors on one full word and tests the finite prefix for the first permanent shift.

| $k$ | Least period $T$ | Increment $D$ | First $n$ such that $M_k(t+T)=M_k(t)+D$ for all $t\ge n$ |
|---:|---:|---:|---:|
| 3 | 4 | 4 | 1 |
| 5 | 24 | 20 | 6 |
| 7 | 120 | 94 | 10 |
| 9 | 1680 | 1276 | 25 |
| 11 | 5040 | 3758 | 33 |
| 13 | 55440 | 40834 | 62 |

For even $k=2h+2$ there is a closed formula. Pair slots $j$ and $b=2h+1-j$, $0\le j\le h$. On the left half, their sum is at most $\lfloor N/b\rfloor$. On the whole central interval $hN/(2h+1)\le x\le (h+1)N/(2h+1)$ the pair is exactly $\lfloor x/b\rfloor+\lfloor(N-x)/b\rfloor$, directly from the two slot bounds. Set $U=\operatorname{lcm}(h+1,\ldots,2h+1)$. When $N\ge(2h+1)U$ the central interval has length at least $U$ and contains a multiple of $U$. All upper bounds are attained there at once. Hence eventually

$$ M_k(N+1)=\sum_{b=h+1}^{2h+1}\lfloor N/b\rfloor . $$

Its first difference counts divisors of $N$ in this range. It reaches its largest value exactly at multiples of $U$. Any eventual period must preserve those multiples, so the least period is exactly $U$.

## Reproduce the computations

The JavaScript checkers require Node.js and its standard library. Run the following commands in this directory.

~~~sh
node check_degree_envelope.cjs 3 5 7 9 11 13
node first_13_degree_witness.cjs
node verify_ap_degree_periods.cjs
~~~

The companion file verify_ap_degree_levels.cjs defines the shared parameters and checks the slot counts against direct progression enumeration for small intervals. The concrete lower bound in LevelThirteen.lean imports the cited team's unmodified Bridge.lean, which imports Multiplicity.lean at the linked commit. Compile those two files in order, then LevelThirteen.lean, using the pinned Lean and Mathlib environment. The unrestricted Erdős extremal function $r_k(N)$ remains a different problem.
