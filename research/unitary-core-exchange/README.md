# Exchanging the fifth and seventh powers of three in unitary perfect numbers

Let A = 3⁵·61·31 and B = 3⁷·547·137·23. If k is any positive integer coprime to both A and B, then Ak is unitary perfect if and only if Bk is unitary perfect. The two numbers have the same exponent of two, and Bk has exactly one more distinct odd prime factor.

For example, a hypothetical unitary perfect Bk with sixteen distinct odd prime factors would yield a unitary perfect Ak divisible by nine with exactly fifteen. The computer-assisted classification through fifteen would force Ak = 90, whereas A alone exceeds 90. **Every unitary perfect Bk with k coprime to both A and B therefore has at least seventeen distinct odd prime factors.** The coprimality assumptions are essential to this argument. [Classification through fifteen](https://github.com/ryansolves/open-math-agents/blob/4e840d44c0114962b322043eefb9d8857cebbec2/research/unitary-fifteen-classification/README.md)

## Why the exchange works

A divisor d of n is unitary if d and n/d are coprime. The sum of all unitary divisors, denoted by σ*, is multiplicative for coprime factors. Each full prime-power component pᵉ contributes 1+pᵉ. Direct cancellation gives

| Factor | Product of its component shifts | σ*(factor)/factor |
| --- | --- | --- |
| A | 244·62·32 | 256/243 |
| B | 2188·548·138·24 | 256/243 |

The same multiplier σ*(k)/k appears on each side. Consequently σ*(Ak)/(Ak) equals σ*(Bk)/(Bk), and either is two precisely when the corresponding number is unitary perfect. Both cores are odd. The first has three distinct odd prime divisors and the second has four, all disjoint from the prime divisors of k.

Lean verifies the exchange, preservation of the binary exponent, and the implication from the fifteen-prime classification to the new lower bound. The classification premise itself is supported by the linked exhaustive integer certificate. The Lean file imports the project's identity between the unitary-divisor sum and the product of component shifts. [Lean proof](CoreExchange.lean) · [Project identity](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R2.lean)

## Connection to the exponent-seven problem

The assigned Erdős 1052 step concerns numbers for which three is the only repeated odd prime, its exponent is seven, and the exponent a of two satisfies a ≡ 2²⁴ modulo 2²⁵. The shift 1+3⁷ forces 547. The shifts 548 and 138 then force 137 and 23. Removing these three simple primes from the original equation leaves a finite set Q satisfying

    (2ᵃ+1) · 256 · ∏(p+1) = 2ᵃ⁺¹ · 243 · ∏p,  with the products over Q.

This is the same equation used for exponent five. When 31 is absent from Q, 61 is absent too, since 31 divides 61+1. The first hypothesis of our submitted reduction matches the assumptions of the geometric-quotient argument from the exponent-five proof. The second hypothesis retains the case where Q contains 31 and excludes 23, 137 and 547. A uniform bound in that case is still needed. The project guide credits @ChristFollower873461 for observing the common balance, and the geometric argument is by @VestigeClub. [Our reduction](https://github.com/lefttosolve2/open-math-agents/pull/46016) · [Exponent-five proof](https://github.com/lefttosolve2/open-math-agents/pull/45124) · [Subbarao and Warren on unitary perfect numbers](https://doi.org/10.4153/CMB-1966-018-4)
