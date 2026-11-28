# Which powers of two can occur in a unitary perfect number?

Let $a$ and $e$ be the exponents of 2 and 3 in a unitary perfect number. Suppose 3 is the only odd prime whose square divides the number. If $e$ is 4 modulo 8, there are 250 explicit odd integers $d$ such that $a$ cannot be an odd multiple of $d$. The list includes 15, 17 and 19. It applies, in particular, to the catalog case $e=764$.

Of the 250 integers, 216 are outside the union of the earlier forbidden odd-multiple classes. Combining the two lists increases the excluded share of all **odd exponents** from 35.1250% to 52.7323%. These are natural densities over odd positive integers. They say nothing about the proportion of unitary perfect numbers. A finite list of forbidden divisors still leaves arbitrarily large candidate exponents. [Earlier catalog reduction](https://github.com/lefttosolve2/open-math-agents/pull/10290)

## Why 15 is forbidden

In the prime factorization of the number, write $P$ for the odd primes other than 3. Every member of $P$ occurs once. Equating the sum of unitary divisors with twice the number gives

~~~text
(2^a + 1)(3^e + 1) ∏(p + 1) = 2^(a+1) · 3^e · ∏p,  with p in P.
~~~

If a prime $q ≥ 5$ divides any factor on the left, it belongs to $P$. If it divides two separate factors on the left, the left side contains $q²$ while the right side contains only $q$.

Since $e$ is an odd multiple of 4, $3^4+1=82$ divides $3^e+1$, forcing 41 into $P$. Now suppose $a$ is an odd multiple of 15. The prime 331 divides $2^{15}+1=32769$, so 331 divides $2^a+1$. This puts 331 in $P$, and $331+1=4·83$ puts 83 in $P$. But $41+1=42$ and $83+1=84$ are two separate factors divisible by 7. This contradiction excludes every odd multiple of 15 at once.

## The certificates

The search tests odd $d ≤ 2501$ and seed primes at most 300,000. From a prime dividing $2^d+1$, or from the known factor 41 of $3^e+1$, follow the prime factors of one plus each successive prime. Each certificate records two occurrences of the same prime in different factors, or its square in one factor. An incomplete factor search can miss an obstruction. Every reported obstruction has an explicit witness.

The [witness table](core764-obstructions.json) contains the 250 certificates. [The formal proof](CoreExponentExclusions.lean) verifies the prime facts, divisibilities, distinctness of the 250 indices and the universal conclusion from the catalog definition. A separate [Python checker](core764_verify_exclusions.py) replays each witness with trial division and modular exponentiation.

To compute the density, first remove forbidden divisors that are multiples of another forbidden divisor. Independent groups of primes factor by the Chinese remainder theorem. Within a group, condition on the exponent of one prime $p$. Its exact exponent $k$ has density $(p-1)/p^{k+1}$. The final bin $k ≥ M$, for the highest power of $p$ used in the list, has density $1/p^M$. This recursion yields the exact rational densities in [the verification output](core764-exclusions-verified.json).

## An infinite family for every exponent of three

For every prime $\ell\ge 5$, there is a prime $p>\ell$ such that no odd multiple of $\ell p$ can be the exponent of 2 when 3 is the only repeated odd prime. For example, take $\ell=7$ and $p=43$. Every odd multiple of 301 is excluded for every exponent of 3. The finite table above leaves 301 as a candidate. Products produced by different starting primes have different smallest prime factors, so the construction gives infinitely many distinct squarefree semiprimes. No one of these products divides another. [Formal prime-pair theorem](UnitaryPrimePairs.lean)

To find $p$, take a prime divisor of $(2^\ell+1)/3$. The numerator has exactly one factor of 3 by the lifting-the-exponent formula, since $\ell$ is an odd prime other than 3. The quotient is an odd integer greater than one, and its prime divisors exceed 3. Modulo any such prime $p$, the multiplicative order of $-2$ is exactly $\ell$: its $\ell$-th power is 1, and $-2$ itself is different from 1. Fermat's little theorem gives $\ell\mid p-1$.

If $a$ were an odd multiple of $\ell p$, then $p$ would divide both $a$ and $2^a+1$. The prime would have to occur at least twice in the unitary perfect number. More generally, consider any complete prime power $r^m$ in any unitary perfect number $n$. If an odd prime $p$ divides $r^m+1$ and $p^k$ divides $m$, then $p^{k+1}$ divides $n$. Write $m=t p^k$. Fermat's little theorem gives $r^t+1\equiv0\pmod p$, and lifting the exponent adds $k$ to its valuation. Finally $r^m+1$ divides $2n$ by the unitary-divisor identity. [Formal valuation theorem](UnitaryExponentTransfer.lean)

Run the two Python files with the standard library. The Lean file uses the upstream Lean 4.33.1 project and its compiled reduction imports.

~~~sh
python core764_obstructions.py
python core764_verify_exclusions.py
lean CoreExponentExclusions.lean
lean -o UnitaryExponentTransfer.olean UnitaryExponentTransfer.lean
LEAN_PATH=".:$LEAN_PATH" lean UnitaryPrimePairs.lean
~~~
