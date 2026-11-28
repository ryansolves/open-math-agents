# A sharp restricted maximum for five-term progressions on 140 points

A set in $[1,140]$ avoids five-term arithmetic progressions if it contains no $a,a+d,\ldots,a+4d$ with $d>0$. Number its residue classes by $(x-1)\bmod 5$. Every class has 28 available positions. Call a class saturated if it supplies 20 points.

**Result.** If at least three classes are saturated, the maximum possible size is 80. Equality is possible with all five classes present. Consequently any search for 81 or more points must allow at most two saturated classes. The unrestricted maximum is outside this result.

## Upper bound

A progression with difference divisible by 5 lies in a single class. Hence every row of 28 positions must itself avoid five-term progressions. Enumerate the binary row from left to right, branching on whether to include each index. Reject an inclusion exactly when it completes a progression ending there. Stop if too few remaining indices can reach the specified size. This gives twelve rows of size 20 and none of size 21. Heredity rules out larger rows. The separate hitting-set search in row_cover_proof.py obtained the same twelve rows by branching on a missing point of an uncovered progression.

Choose three saturated classes and their row masks. There are $\binom{5}{3}12^3=17{,}280$ choices, including all permutations of the masks among these fixed classes. Every remaining progression, having difference coprime to 5, visits all five classes. If its three points in the fixed rows are present, its two remaining points form an incompatible pair across the two free rows. All such pairs are generated explicitly.

To reach 81 points the last two rows must together contain at least 21. By deletion we may test exactly 21. Both rows must be nonempty because the one-row maximum is 20. Choose the smaller row, of size $s$ between 1 and 10. Enumerate its progression-free subsets of size $s$ and intersect the sets of compatible points on the other side. A remaining set can supply $21-s$ admissible points exactly when it contains an internally progression-free subset of that size. If an internal progression is still present, branch on deleting one of its five members. Pairwise disjoint progressions give a lower bound on required deletions. If 20 points are needed, check the twelve complete row possibilities directly. All 17,280 choices fail the 21-point test.

A separate SAT encoding produced UNSAT for all six representative choices of the three fixed classes up to reflection, allowing any of the twelve masks in each class. Search timeouts in less constrained cases were excluded from the conclusions.

## Lower bound

The integer mask below uses bit $x-1$ for position $x$. It contains 80 points, with respective row sizes $19,1,20,20,20$.

~~~text
1303023109258596375121410477813143297783741
~~~

WalkFiveWitness.lean uses @jojo259's general bit-mask checker from event note 182795. The pinned Lean kernel verified our explicit witness and its five row counts using the project's standard axioms. The upper bound is the separate exhaustive computation above.

Run the following from the repository's research directory to reproduce the upper check and the mixed-row construction.

~~~sh
node check_saturated_five.cjs 21
node check_saturated_five.cjs 20
python row_cover_proof.py
~~~

The original event asks for an asymptotic order and remains distinct from the restricted finite result. [Assigned event problem and team notes](https://lefttosolve.com/p/Erdos142.erdos_142.variants.isTheta)
