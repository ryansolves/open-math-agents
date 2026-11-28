# Independence roots of all prism graphs

**Theorem.** For $n\ge3$, the independence polynomial of $GP(n,1)=C_n\square K_2$ has only real roots exactly when $n=3$. In particular, the $k=1$ case of Pandey's revised conjecture on eventual non-real-rootedness has the sharp threshold $N(1)=4$.

Each coefficient $a_j$ counts independent sets of $j$ vertices. The author's revised paper reports numerical observations for the prisms through $n=20$ and formulates the conjecture for every fixed step $k$. The proof below applies to all prism lengths. The catalog entry corresponds to the earlier parity conjecture. [Revised paper, Section 4](https://github.com/Rohan-Pandey1729/polynomial-independence/blob/main/paper/main.pdf) · [Original arXiv version](https://arxiv.org/abs/2601.03293)

## Count the three leading coefficients

Regard a prism as a circular table with two rows of $n$ seats. At most one seat can be chosen in a column. Within a run of consecutive chosen columns the rows must alternate, so each run contributes two choices. With no empty columns there are two possibilities for even $n$ and zero for odd $n$.

Write $h$ for the number of empty columns. With $1\le h<n$ and $r$ runs of empty columns, there are also $r$ runs of occupied columns. Mark the start of an empty run. We may choose its position in $n$ ways, then choose positive lengths for the $r$ empty and $r$ occupied runs. Each pattern was marked $r$ times. Consequently

$$
a_{n-h}=\sum_{r=1}^{\min(h,n-h)}
 \frac{n}{r}\binom{h-1}{r-1}\binom{n-h-1}{r-1}2^r .
$$

For $n\ge5$ this gives

$$
a_{n-1}=2n,\qquad a_{n-2}=2n(n-2),\qquad
a_{n-3}=\frac{2n}{3}(2n^2-12n+19).
$$

The first two formulas also hold at $n=4$.

## A necessary inequality for real roots

If a real polynomial of degree $d\ge2$ with positive coefficients has all roots real, they are negative. Write its roots as $-t_i$. The two coefficient ratios just below the leading term are $\sum_i t_i$ and $\sum_{i<j}t_it_j$. The inequality $d\sum_i t_i^2\ge(\sum_i t_i)^2$ then gives

$$
(d-1)a_{d-1}^2\ \ge\ 2d\,a_d a_{d-2}.
$$

For even $n\ge4$, $d=n$ and $a_d=2$. Substituting the counts would require $n-1\ge2(n-2)$, impossible.

For odd $n\ge7$, $d=n-1$. Substitution would require

$$
3(n-2)^3\ \ge\ 2(n-1)(2n^2-12n+19).
$$

The right side minus the left side is $n^3-10n^2+26n-14$. Writing $n=7+s$ gives $s^3+11s^2+33s+21>0$. Thus the polynomial has a nonreal conjugate pair for every such $n$.

## The two small odd prisms

At $n=5$, the same count gives $P(x)=1+10x(1+x)^3$. Its derivative is $10(1+x)^2(1+4x)$. It strictly decreases up to $-1/4$ and strictly increases thereafter, with $P(-1)=1$ and $P(-1/4)=-7/128$. It tends to positive infinity at both ends. Thus there are precisely two simple real roots among its four roots.

At $n=3$, the two triangles and the three spokes give $P(x)=1+6x+6x^2$. Its discriminant is 12 and both roots are real. This completes the classification.

The independent checker constructs the graph, counts sets by vertex deletion, and counts distinct real roots with exact polynomial arithmetic. It also checks the leading-coefficient identities by a separate three-state transfer recurrence.
