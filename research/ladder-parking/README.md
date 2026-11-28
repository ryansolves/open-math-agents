# Parking on a two-row grid

Consider a ladder with two rows and $n$ columns. Adjacent seats in a row and the two seats in a column exclude each other. In the sequential model, repeatedly choose an available seat uniformly and block its neighbors. In the static model, choose uniformly from all maximal independent sets. A column can hold at most one person.

**Theorem.** In every interior column the probability of a vacancy under sequential parking is at most $9/10$ of the static vacancy probability. The factor is sharp at column 3 of the five-column ladder. For $n\ge2$, sequential parking fills at least $(n-2)/36$ more seats in expectation. The means agree for $n=1,2$ and differ strictly for every $n\ge3$.

The November 2026 parking paper points out this mean comparison as a consequence that its conjecture would imply. Its general conjecture has a catalog counterexample. The stronger comparison of all tail probabilities on the ladder is a separate question. Earlier work computed both limiting densities and the sequential generating function. The argument below uses neither limit. [Parking paper, Section 5.4](https://arxiv.org/html/2611.14718v1#S5.SS4) · [Chern, Hwang and Tsai, Sections 3 and 7](https://arxiv.org/pdf/1406.0614) · [Accepted catalog counterexample](https://github.com/lefttosolve2/open-math-agents/pull/9000)

## Sequential vacancy

Assign all seats independent uniform arrival times on $[0,1]$. Accept a seat if its earlier neighbors have all been rejected. The order of the remaining available seats stays uniform after each acceptance, giving the sequential rule. Every end column fills in any maximal configuration. If an end were empty, both its rows would need blockers in the adjoining column, and those two blockers are adjacent.

Delete the column under observation, leaving independent ladders of lengths $a,b\ge1$. On an isolated length-$k$ ladder let $T_k$ be the arrival time of the accepted seat at the end facing the cut, and put $q_k=\mathbb E[1-T_k]$. The row of this seat is fair and independent of $T_k$ by row symmetry. The deleted column stays empty exactly when the two facing seats occupy opposite rows and each arrives before the central seat in its own row. Indeed, as long as the two central seats are rejected, the uncut process and the two isolated processes agree outside the cut. Conversely, the stated arrival inequalities ensure that both central seats are rejected, by induction in arrival order. Conditioning on the isolated processes gives

    sequential vacancy = q_a q_b / 2.

The end occupant arrives no earlier than the minimum of its two original clocks, so $q_k\le 2/3$. For $k=2$, the four seats form a cycle. The first arrival has mean $1/5$. With probability one half it is at the observed end and itself occupies that end. Otherwise the surviving seat at that end has a uniform time between the first arrival and 1. Thus $q_2=(4/5+2/5)/2=3/5$.

## Static vacancy

Both ends are occupied. Two consecutive empty columns cannot occur, since the left empty column would have to be blocked in both rows from its left. Consecutive occupied columns in the ordered list of occupied columns therefore have distance 1 or 2. Their rows must alternate, by independence when the distance is 1 and by maximality when it is 2. Conversely, any such list with alternating rows gives a maximal independent set.

After choosing the first row, these lists are compositions of $n-1$ with parts 1 and 2. There are $F_n$ of them, with $F_1=F_2=1$. An empty column with $a,b$ columns on its sides cuts a maximal configuration into two maximal configurations whose facing rows are opposite. Hence its static vacancy probability is $F_aF_b/F_{a+b+1}$. Writing $r_k=F_{k+1}/F_k$, the Fibonacci addition identity gives

    static vacancy = 1 / (1 + r_a r_b).

Here $r_1=1, r_2=2, r_3=3/2$. For $k\ge3$, $r_k\in[3/2,5/3]$, since $x\mapsto1+1/x$ preserves this interval.

## Comparison and sharpness

The ratio of the two vacancy probabilities is $q_aq_b(1+r_ar_b)/2$. If neither length is 2, the ratio is at most $(2/3)^2(1+(5/3)^2)/2=68/81$. If exactly one length is 2, it is at most $(3/5)(2/3)(1+2(5/3))/2=13/15$. If both are 2, it is exactly $(3/5)^2(1+2^2)/2=9/10$. The last case gives vacancies $9/50$ and $1/5$. The end columns always agree.

## A lower bound on the difference of the means

Let $s_n$ be the static mean occupancy. Splitting the compositions according to their first part gives $s_1=1, s_2=2$ and

    s_n = 1 + (F_(n-1) s_(n-1) + F_(n-2) s_(n-2)) / F_n    (n >= 3).

Since $F_{n-1}\le2F_{n-2}$, we have $F_{n-2}/F_n\ge1/3$. Substitution into the recurrence proves $s_n\le(3n+2)/4$ by induction. The two end columns fill, and every other column has sequential vacancy at most $(2/3)^2/2=2/9$. For $n\ge2$ its sequential mean is at least $2+7(n-2)/9$. Subtracting the static upper bound yields $(n-2)/36$.

The accompanying Python verifier uses exact fractions. It conditions directly on the first accepted vertex to compute the sequential marginals and independently enumerates maximal independent sets on small ladders. The inequalities above prove the result for all lengths.
