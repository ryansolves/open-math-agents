# A forced divisor of the repeated odd part of a unitary perfect number

Suppose the odd primes occurring to exponent one in a unitary perfect number are exactly 3, 5, 7 and 13. Write the number as $2^a(3·5·7·13)c$, where every prime in the odd factor $c$ occurs at least twice. Either the number is **87,360**, or $a$ is even, $a≥10$, and **450,241 or 243,049 divides $c$**. If $a≡2$ modulo 4, the first divisor is compulsory.

The public team working on [Erdős 1052, step H1](https://lefttosolve.com/p/Erdos1052.erdos_1052.R2.H1) previously reported an even-exponent classification and forced square alternatives. We give an independent numerical certificate for the fixed support, exclude exponent eight and record the ensuing prime divisibility. The general step asks for a uniform upper bound across all supports with at least four simple odd primes. It remains open.

## Proof

For a prime-power factor $p^e$, the two unitary divisors are 1 and $p^e$. Multiplicativity gives a unitary divisor sum equal to the product of the shifts $1+p^e$. For a unitary perfect number this product is twice the number. The four simple odd primes contribute an abundancy ratio of 128/65. The required ratio of the core is therefore

    σ*$c$/c = (65/64) · 2^a/$2^a+1$.

The four shifts 4, 6, 8 and 14 use seven factors of two. Hence the sum of the 2-adic valuations of the core shifts is $a-6$. Every core shift is even, so $a≥6$, and equality forces $c=1$. Direct multiplication checks 87,360. If $a$ were odd, both $1+2^a$ and 6 would supply a factor of three, whereas the right side $2n$ contains only one.

For $a=8$, the prime 257 divides $2^a+1$ and therefore divides the core. There are at most two core primes by the valuation budget. Any second one is at least 11. The largest possible core ratio is at most $(1+1/257²)(1+1/11²)=8058100/7991929<260/257 $, below the required ratio.

For $a≥10$, the required ratio increases with $a$ and is at least $208/205$. Suppose neither 11 nor 17 occurs to exponent exactly two. In bounding the ratio from above, give these primes exponent three and every other eligible prime exponent two. Missing primes may be included because each factor exceeds one. The [exact rational calculation](unitary-four-core.py) multiplies the 559 eligible primes through 4096, omitting 13. For the rest, $1+1/k²<k²/(k²-1)$. The product of the latter factors over **all integers** from $K+1$ to $M$ telescopes to $ $K+1$M/[K(M+1)] $. With $K=4096$, the upper bound including this tail is below $1014353/1000000<208/205$. Thus at least one of 11 and 17 occurs to exponent exactly two.

If 11 occurs exactly twice, its shift $122=2·61$ forces 61 to divide the number. The support hypothesis makes its exponent at least two, giving $(11·61)^2=450241 $ as a divisor of $c$. If 17 occurs exactly twice, its shift $290=2·5·29$ similarly forces $(17·29)^2=243049 $. In the latter case 290 supplies the unique factor of five in $2n$. For $a≡2$ modulo 4, $2^a+1$ supplies another, excluding this alternative.

Run `python unitary-four-core.py` using Python's standard library. The [certificate output](unitary-four-core.json) records the rational comparisons.
