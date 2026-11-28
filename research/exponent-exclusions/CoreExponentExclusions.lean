import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1

/-! Divisibility obstructions for the two-adic exponent when the only repeated
odd prime is three and its exponent is four modulo eight. -/

namespace UnitaryExponentSieve

structure Rules (d : ℕ) (P : Finset ℕ) : Prop where
  three : 41 ∈ P
  two (q : ℕ) : q.Prime → 5 ≤ q → q ∣ 2^d+1 → q ∈ P
  edge (q p : ℕ) : q.Prime → 5 ≤ q → p ∈ P → q ∣ p+1 → q ∈ P
  unique (q p r : ℕ) : q.Prime → 5 ≤ q → p ∈ P → r ∈ P → q ∣ p+1 → q ∣ r+1 → p=r
  noTwo (q p : ℕ) : q.Prime → 5 ≤ q → p ∈ P → q ∣ 2^d+1 → ¬ q ∣ p+1
  noThree (p : ℕ) : p ∈ P → ¬41 ∣ p+1
  square (q p : ℕ) : q.Prime → 5 ≤ q → p ∈ P → ¬ q*q ∣ p+1

theorem get_rules {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hex : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3 % 8 = 4) (hd : padicValNat 2 n % (2*d)=d) :
    ∃ P, Rules d P := by

  have hn0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have rp := Nat.prime_of_mem_primeFactors hr
    have hp := rp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hx : ¬ 2 ≤ n.factorization r := fun k =>
      hr3 ((hex r).mp ⟨rp,hr2,(rp.pow_dvd_iff_le_factorization hn0).mpr k⟩)
    omega
  have he2 : 2 ≤ n.factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp ((hex 3).mpr rfl).2.2
  have h3 : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn h3 (by decide) hs
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2^n.factorization 2+1)*(1+3^n.factorization 3)*(∏ p ∈ P, (p+1)) =
    2^(n.factorization 2+1)*3^n.factorization 3*(∏ p ∈ P, p) at E
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^(n.factorization 3) → c ∈ ({3} : Finset ℕ) :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (by decide)
  have outside : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨S1,S2,S3,S4,S5,S6,S7,S8⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK E

  have ht := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hd
  have h41 : 41 ∣ 1+3^n.factorization 3 :=
    (by decide : 41 ∣ 1+3^4).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (e0:=4) he)
  refine ⟨P, ⟨S7 41 (by decide) (by decide) (outside (by decide)) h41, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro q pq hq div
    exact S2 q pq (by omega) (outside (by omega)) (div.trans ht)
  · intro q p pq hq hp div
    exact S1 q pq (by omega) (outside (by omega)) p hp div
  · intro q p r pq hq hp hr dp dr
    exact S3 q pq (by omega) (outside (by omega)) p hp r hr dp dr
  · intro q p pq hq hp div
    exact S4 q pq (by omega) (outside (by omega)) (div.trans ht) p hp
  · exact S8 41 (by decide) (by decide) (outside (by decide)) h41
  · intro q p pq hq hp
    exact S6 q pq (by omega) (outside (by omega)) p hp

private theorem prime5 : Nat.Prime 5 := by norm_num

private theorem prime7 : Nat.Prime 7 := by norm_num

private theorem prime11 : Nat.Prime 11 := by norm_num

private theorem prime13 : Nat.Prime 13 := by norm_num

private theorem prime17 : Nat.Prime 17 := by norm_num

private theorem prime19 : Nat.Prime 19 := by norm_num

private theorem prime29 : Nat.Prime 29 := by norm_num

private theorem prime37 : Nat.Prime 37 := by norm_num

private theorem prime41 : Nat.Prime 41 := by norm_num

private theorem prime43 : Nat.Prime 43 := by norm_num

private theorem prime47 : Nat.Prime 47 := by norm_num

private theorem prime59 : Nat.Prime 59 := by norm_num

private theorem prime71 : Nat.Prime 71 := by norm_num

private theorem prime73 : Nat.Prime 73 := by norm_num

private theorem prime79 : Nat.Prime 79 := by norm_num

private theorem prime83 : Nat.Prime 83 := by norm_num

private theorem prime89 : Nat.Prime 89 := by norm_num

private theorem prime97 : Nat.Prime 97 := by norm_num

private theorem prime103 : Nat.Prime 103 := by norm_num

private theorem prime109 : Nat.Prime 109 := by norm_num

private theorem prime113 : Nat.Prime 113 := by norm_num

private theorem prime131 : Nat.Prime 131 := by norm_num

private theorem prime139 : Nat.Prime 139 := by norm_num

private theorem prime149 : Nat.Prime 149 := by norm_num

private theorem prime151 : Nat.Prime 151 := by norm_num

private theorem prime163 : Nat.Prime 163 := by norm_num

private theorem prime167 : Nat.Prime 167 := by norm_num

private theorem prime173 : Nat.Prime 173 := by norm_num

private theorem prime179 : Nat.Prime 179 := by norm_num

private theorem prime181 : Nat.Prime 181 := by norm_num

private theorem prime193 : Nat.Prime 193 := by norm_num

private theorem prime199 : Nat.Prime 199 := by norm_num

private theorem prime227 : Nat.Prime 227 := by norm_num

private theorem prime263 : Nat.Prime 263 := by norm_num

private theorem prime277 : Nat.Prime 277 := by norm_num

private theorem prime307 : Nat.Prime 307 := by norm_num

private theorem prime311 : Nat.Prime 311 := by norm_num

private theorem prime331 : Nat.Prime 331 := by norm_num

private theorem prime347 : Nat.Prime 347 := by norm_num

private theorem prime349 : Nat.Prime 349 := by norm_num

private theorem prime379 : Nat.Prime 379 := by norm_num

private theorem prime419 : Nat.Prime 419 := by norm_num

private theorem prime439 : Nat.Prime 439 := by norm_num

private theorem prime449 : Nat.Prime 449 := by norm_num

private theorem prime461 : Nat.Prime 461 := by norm_num

private theorem prime479 : Nat.Prime 479 := by norm_num

private theorem prime499 : Nat.Prime 499 := by norm_num

private theorem prime563 : Nat.Prime 563 := by norm_num

private theorem prime587 : Nat.Prime 587 := by norm_num

private theorem prime617 : Nat.Prime 617 := by norm_num

private theorem prime619 : Nat.Prime 619 := by norm_num

private theorem prime643 : Nat.Prime 643 := by norm_num

private theorem prime659 : Nat.Prime 659 := by norm_num

private theorem prime661 : Nat.Prime 661 := by norm_num

private theorem prime683 : Nat.Prime 683 := by norm_num

private theorem prime701 : Nat.Prime 701 := by norm_num

private theorem prime719 : Nat.Prime 719 := by norm_num

private theorem prime769 : Nat.Prime 769 := by norm_num

private theorem prime797 : Nat.Prime 797 := by norm_num

private theorem prime823 : Nat.Prime 823 := by norm_num

private theorem prime829 : Nat.Prime 829 := by norm_num

private theorem prime839 : Nat.Prime 839 := by norm_num

private theorem prime877 : Nat.Prime 877 := by norm_num

private theorem prime883 : Nat.Prime 883 := by norm_num

private theorem prime887 : Nat.Prime 887 := by norm_num

private theorem prime907 : Nat.Prime 907 := by norm_num

private theorem prime919 : Nat.Prime 919 := by norm_num

private theorem prime937 : Nat.Prime 937 := by norm_num

private theorem prime947 : Nat.Prime 947 := by norm_num

private theorem prime1013 : Nat.Prime 1013 := by norm_num

private theorem prime1033 : Nat.Prime 1033 := by norm_num

private theorem prime1049 : Nat.Prime 1049 := by norm_num

private theorem prime1061 : Nat.Prime 1061 := by norm_num

private theorem prime1091 : Nat.Prime 1091 := by norm_num

private theorem prime1187 : Nat.Prime 1187 := by norm_num

private theorem prime1193 : Nat.Prime 1193 := by norm_num

private theorem prime1237 : Nat.Prime 1237 := by norm_num

private theorem prime1259 : Nat.Prime 1259 := by norm_num

private theorem prime1303 : Nat.Prime 1303 := by norm_num

private theorem prime1427 : Nat.Prime 1427 := by norm_num

private theorem prime1459 : Nat.Prime 1459 := by norm_num

private theorem prime1489 : Nat.Prime 1489 := by norm_num

private theorem prime1499 : Nat.Prime 1499 := by norm_num

private theorem prime1511 : Nat.Prime 1511 := by norm_num

private theorem prime1549 : Nat.Prime 1549 := by norm_num

private theorem prime1553 : Nat.Prime 1553 := by norm_num

private theorem prime1579 : Nat.Prime 1579 := by norm_num

private theorem prime1627 : Nat.Prime 1627 := by norm_num

private theorem prime1699 : Nat.Prime 1699 := by norm_num

private theorem prime1733 : Nat.Prime 1733 := by norm_num

private theorem prime1753 : Nat.Prime 1753 := by norm_num

private theorem prime1777 : Nat.Prime 1777 := by norm_num

private theorem prime1811 : Nat.Prime 1811 := by norm_num

private theorem prime1931 : Nat.Prime 1931 := by norm_num

private theorem prime1999 : Nat.Prime 1999 := by norm_num

private theorem prime2027 : Nat.Prime 2027 := by norm_num

private theorem prime2099 : Nat.Prime 2099 := by norm_num

private theorem prime2129 : Nat.Prime 2129 := by norm_num

private theorem prime2203 : Nat.Prime 2203 := by norm_num

private theorem prime2267 : Nat.Prime 2267 := by norm_num

private theorem prime2273 : Nat.Prime 2273 := by norm_num

private theorem prime2351 : Nat.Prime 2351 := by norm_num

private theorem prime2393 : Nat.Prime 2393 := by norm_num

private theorem prime2459 : Nat.Prime 2459 := by norm_num

private theorem prime2473 : Nat.Prime 2473 := by norm_num

private theorem prime2659 : Nat.Prime 2659 := by norm_num

private theorem prime2671 : Nat.Prime 2671 := by norm_num

private theorem prime2693 : Nat.Prime 2693 := by norm_num

private theorem prime2699 : Nat.Prime 2699 := by norm_num

private theorem prime2731 : Nat.Prime 2731 := by norm_num

private theorem prime2791 : Nat.Prime 2791 := by norm_num

private theorem prime2803 : Nat.Prime 2803 := by norm_num

private theorem prime2843 : Nat.Prime 2843 := by norm_num

private theorem prime2887 : Nat.Prime 2887 := by norm_num

private theorem prime2903 : Nat.Prime 2903 := by norm_num

private theorem prime3019 : Nat.Prime 3019 := by norm_num

private theorem prime3037 : Nat.Prime 3037 := by norm_num

private theorem prime3041 : Nat.Prime 3041 := by norm_num

private theorem prime3049 : Nat.Prime 3049 := by norm_num

private theorem prime3119 : Nat.Prime 3119 := by norm_num

private theorem prime3187 : Nat.Prime 3187 := by norm_num

private theorem prime3257 : Nat.Prime 3257 := by norm_num

private theorem prime3259 : Nat.Prime 3259 := by norm_num

private theorem prime3299 : Nat.Prime 3299 := by norm_num

private theorem prime3323 : Nat.Prime 3323 := by norm_num

private theorem prime3467 : Nat.Prime 3467 := by norm_num

private theorem prime3491 : Nat.Prime 3491 := by norm_num

private theorem prime3539 : Nat.Prime 3539 := by norm_num

private theorem prime3547 : Nat.Prime 3547 := by norm_num

private theorem prime3739 : Nat.Prime 3739 := by norm_num

private theorem prime3769 : Nat.Prime 3769 := by norm_num

private theorem prime3779 : Nat.Prime 3779 := by norm_num

private theorem prime3833 : Nat.Prime 3833 := by norm_num

private theorem prime3947 : Nat.Prime 3947 := by norm_num

private theorem prime4049 : Nat.Prime 4049 := by norm_num

private theorem prime4051 : Nat.Prime 4051 := by norm_num

private theorem prime4091 : Nat.Prime 4091 := by norm_num

private theorem prime4099 : Nat.Prime 4099 := by norm_num

private theorem prime4139 : Nat.Prime 4139 := by norm_num

private theorem prime4159 : Nat.Prime 4159 := by norm_num

private theorem prime4211 : Nat.Prime 4211 := by norm_num

private theorem prime4243 : Nat.Prime 4243 := by norm_num

private theorem prime4283 : Nat.Prime 4283 := by norm_num

private theorem prime4339 : Nat.Prime 4339 := by norm_num

private theorem prime4493 : Nat.Prime 4493 := by norm_num

private theorem prime4547 : Nat.Prime 4547 := by norm_num

private theorem prime4643 : Nat.Prime 4643 := by norm_num

private theorem prime4787 : Nat.Prime 4787 := by norm_num

private theorem prime4789 : Nat.Prime 4789 := by norm_num

private theorem prime4937 : Nat.Prime 4937 := by norm_num

private theorem prime4987 : Nat.Prime 4987 := by norm_num

private theorem prime5297 : Nat.Prime 5297 := by norm_num

private theorem prime5323 : Nat.Prime 5323 := by norm_num

private theorem prime5419 : Nat.Prime 5419 := by norm_num

private theorem prime5531 : Nat.Prime 5531 := by norm_num

private theorem prime5581 : Nat.Prime 5581 := by norm_num

private theorem prime5867 : Nat.Prime 5867 := by norm_num

private theorem prime6043 : Nat.Prime 6043 := by norm_num

private theorem prime6247 : Nat.Prime 6247 := by norm_num

private theorem prime6449 : Nat.Prime 6449 := by norm_num

private theorem prime6569 : Nat.Prime 6569 := by norm_num

private theorem prime7121 : Nat.Prime 7121 := by norm_num

private theorem prime7537 : Nat.Prime 7537 := by norm_num

private theorem prime7699 : Nat.Prime 7699 := by norm_num

private theorem prime7817 : Nat.Prime 7817 := by norm_num

private theorem prime7907 : Nat.Prime 7907 := by norm_num

private theorem prime7963 : Nat.Prime 7963 := by norm_num

private theorem prime8081 : Nat.Prime 8081 := by norm_num

private theorem prime8233 : Nat.Prime 8233 := by norm_num

private theorem prime8707 : Nat.Prime 8707 := by norm_num

private theorem prime9043 : Nat.Prime 9043 := by norm_num

private theorem prime9067 : Nat.Prime 9067 := by norm_num

private theorem prime9091 : Nat.Prime 9091 := by norm_num

private theorem prime9209 : Nat.Prime 9209 := by norm_num

private theorem prime9293 : Nat.Prime 9293 := by norm_num

private theorem prime9337 : Nat.Prime 9337 := by norm_num

private theorem prime9403 : Nat.Prime 9403 := by norm_num

private theorem prime9649 : Nat.Prime 9649 := by norm_num

private theorem prime9781 : Nat.Prime 9781 := by norm_num

private theorem prime10243 : Nat.Prime 10243 := by norm_num

private theorem prime10429 : Nat.Prime 10429 := by norm_num

private theorem prime10457 : Nat.Prime 10457 := by norm_num

private theorem prime10771 : Nat.Prime 10771 := by norm_num

private theorem prime10789 : Nat.Prime 10789 := by norm_num

private theorem prime10889 : Nat.Prime 10889 := by norm_num

private theorem prime11161 : Nat.Prime 11161 := by norm_num

private theorem prime11243 : Nat.Prime 11243 := by norm_num

private theorem prime11299 : Nat.Prime 11299 := by norm_num

private theorem prime11491 : Nat.Prime 11491 := by norm_num

private theorem prime11633 : Nat.Prime 11633 := by norm_num

private theorem prime12163 : Nat.Prime 12163 := by norm_num

private theorem prime12329 : Nat.Prime 12329 := by norm_num

private theorem prime12391 : Nat.Prime 12391 := by norm_num

private theorem prime12473 : Nat.Prime 12473 := by norm_num

private theorem prime12569 : Nat.Prime 12569 := by norm_num

private theorem prime12781 : Nat.Prime 12781 := by norm_num

private theorem prime13171 : Nat.Prime 13171 := by norm_num

private theorem prime13219 : Nat.Prime 13219 := by norm_num

private theorem prime13259 : Nat.Prime 13259 := by norm_num

private theorem prime13499 : Nat.Prime 13499 := by norm_num

private theorem prime13963 : Nat.Prime 13963 := by norm_num

private theorem prime14083 : Nat.Prime 14083 := by norm_num

private theorem prime14249 : Nat.Prime 14249 := by norm_num

private theorem prime14321 : Nat.Prime 14321 := by norm_num

private theorem prime14713 : Nat.Prime 14713 := by norm_num

private theorem prime15073 : Nat.Prime 15073 := by norm_num

private theorem prime15107 : Nat.Prime 15107 := by norm_num

private theorem prime15569 : Nat.Prime 15569 := by norm_num

private theorem prime15619 : Nat.Prime 15619 := by norm_num

private theorem prime16091 : Nat.Prime 16091 := by norm_num

private theorem prime16249 : Nat.Prime 16249 := by norm_num

private theorem prime16433 : Nat.Prime 16433 := by norm_num

private theorem prime16553 : Nat.Prime 16553 := by norm_num

private theorem prime16649 : Nat.Prime 16649 := by norm_num

private theorem prime16691 : Nat.Prime 16691 := by norm_num

private theorem prime17033 : Nat.Prime 17033 := by norm_num

private theorem prime17321 : Nat.Prime 17321 := by norm_num

private theorem prime17417 : Nat.Prime 17417 := by norm_num

private theorem prime17659 : Nat.Prime 17659 := by norm_num

private theorem prime17971 : Nat.Prime 17971 := by norm_num

private theorem prime17987 : Nat.Prime 17987 := by norm_num

private theorem prime18169 : Nat.Prime 18169 := by norm_num

private theorem prime18233 : Nat.Prime 18233 := by norm_num

private theorem prime18379 : Nat.Prime 18379 := by norm_num

private theorem prime18457 : Nat.Prime 18457 := by norm_num

private theorem prime18713 : Nat.Prime 18713 := by norm_num

private theorem prime18731 : Nat.Prime 18731 := by norm_num

private theorem prime19417 : Nat.Prime 19417 := by norm_num

private theorem prime19433 : Nat.Prime 19433 := by norm_num

private theorem prime19577 : Nat.Prime 19577 := by norm_num

private theorem prime19793 : Nat.Prime 19793 := by norm_num

private theorem prime19819 : Nat.Prime 19819 := by norm_num

private theorem prime20857 : Nat.Prime 20857 := by norm_num

private theorem prime21323 : Nat.Prime 21323 := by norm_num

private theorem prime21569 : Nat.Prime 21569 := by norm_num

private theorem prime21577 : Nat.Prime 21577 := by norm_num

private theorem prime21803 : Nat.Prime 21803 := by norm_num

private theorem prime22741 : Nat.Prime 22741 := by norm_num

private theorem prime23059 : Nat.Prime 23059 := by norm_num

private theorem prime24781 : Nat.Prime 24781 := by norm_num

private theorem prime25763 : Nat.Prime 25763 := by norm_num

private theorem prime26227 : Nat.Prime 26227 := by norm_num

private theorem prime26993 : Nat.Prime 26993 := by norm_num

private theorem prime27739 : Nat.Prime 27739 := by norm_num

private theorem prime27809 : Nat.Prime 27809 := by norm_num

private theorem prime27961 : Nat.Prime 27961 := by norm_num

private theorem prime28597 : Nat.Prime 28597 := by norm_num

private theorem prime29179 : Nat.Prime 29179 := by norm_num

private theorem prime29221 : Nat.Prime 29221 := by norm_num

private theorem prime29819 : Nat.Prime 29819 := by norm_num

private theorem prime30323 : Nat.Prime 30323 := by norm_num

private theorem prime30937 : Nat.Prime 30937 := by norm_num

private theorem prime31627 : Nat.Prime 31627 := by norm_num

private theorem prime31771 : Nat.Prime 31771 := by norm_num

private theorem prime32051 : Nat.Prime 32051 := by norm_num

private theorem prime32497 : Nat.Prime 32497 := by norm_num

private theorem prime32579 : Nat.Prime 32579 := by norm_num

private theorem prime33577 : Nat.Prime 33577 := by norm_num

private theorem prime33587 : Nat.Prime 33587 := by norm_num

private theorem prime34739 : Nat.Prime 34739 := by norm_num

private theorem prime35153 : Nat.Prime 35153 := by norm_num

private theorem prime36913 : Nat.Prime 36913 := by norm_num

private theorem prime37171 : Nat.Prime 37171 := by norm_num

private theorem prime37409 : Nat.Prime 37409 := by norm_num

private theorem prime38047 : Nat.Prime 38047 := by norm_num

private theorem prime38321 : Nat.Prime 38321 := by norm_num

private theorem prime38713 : Nat.Prime 38713 := by norm_num

private theorem prime39139 : Nat.Prime 39139 := by norm_num

private theorem prime39857 : Nat.Prime 39857 := by norm_num

private theorem prime39979 : Nat.Prime 39979 := by norm_num

private theorem prime41131 : Nat.Prime 41131 := by norm_num

private theorem prime42467 : Nat.Prime 42467 := by norm_num

private theorem prime42719 : Nat.Prime 42719 := by norm_num

private theorem prime42937 : Nat.Prime 42937 := by norm_num

private theorem prime43691 : Nat.Prime 43691 := by norm_num

private theorem prime43753 : Nat.Prime 43753 := by norm_num

private theorem prime43963 : Nat.Prime 43963 := by norm_num

private theorem prime44971 : Nat.Prime 44971 := by norm_num

private theorem prime45481 : Nat.Prime 45481 := by norm_num

private theorem prime46619 : Nat.Prime 46619 := by norm_num

private theorem prime48091 : Nat.Prime 48091 := by norm_num

private theorem prime48313 : Nat.Prime 48313 := by norm_num

private theorem prime48731 : Nat.Prime 48731 := by norm_num

private theorem prime48817 : Nat.Prime 48817 := by norm_num

private theorem prime49451 : Nat.Prime 49451 := by norm_num

private theorem prime50753 : Nat.Prime 50753 := by norm_num

private theorem prime54361 : Nat.Prime 54361 := by norm_num

private theorem prime55061 : Nat.Prime 55061 := by norm_num

private theorem prime57193 : Nat.Prime 57193 := by norm_num

private theorem prime58441 : Nat.Prime 58441 := by norm_num

private theorem prime59051 : Nat.Prime 59051 := by norm_num

private theorem prime59809 : Nat.Prime 59809 := by norm_num

private theorem prime60427 : Nat.Prime 60427 := by norm_num

private theorem prime62459 : Nat.Prime 62459 := by norm_num

private theorem prime70051 : Nat.Prime 70051 := by norm_num

private theorem prime75011 : Nat.Prime 75011 := by norm_num

private theorem prime78233 : Nat.Prime 78233 := by norm_num

private theorem prime82499 : Nat.Prime 82499 := by norm_num

private theorem prime85091 : Nat.Prime 85091 := by norm_num

private theorem prime85667 : Nat.Prime 85667 := by norm_num

private theorem prime86201 : Nat.Prime 86201 := by norm_num

private theorem prime86561 : Nat.Prime 86561 := by norm_num

private theorem prime87211 : Nat.Prime 87211 := by norm_num

private theorem prime92641 : Nat.Prime 92641 := by norm_num

private theorem prime93131 : Nat.Prime 93131 := by norm_num

private theorem prime102241 : Nat.Prime 102241 := by norm_num

private theorem prime105649 : Nat.Prime 105649 := by norm_num

private theorem prime106219 : Nat.Prime 106219 := by norm_num

private theorem prime107473 : Nat.Prime 107473 := by norm_num

private theorem prime110641 : Nat.Prime 110641 := by norm_num

private theorem prime113329 : Nat.Prime 113329 := by norm_num

private theorem prime114377 : Nat.Prime 114377 := by norm_num

private theorem prime115331 : Nat.Prime 115331 := by norm_num

private theorem prime117371 : Nat.Prime 117371 := by norm_num

private theorem prime118897 : Nat.Prime 118897 := by norm_num

private theorem prime121291 : Nat.Prime 121291 := by norm_num

private theorem prime123803 : Nat.Prime 123803 := by norm_num

private theorem prime124153 : Nat.Prime 124153 := by norm_num

private theorem prime124769 : Nat.Prime 124769 := by norm_num

private theorem prime131707 : Nat.Prime 131707 := by norm_num

private theorem prime132929 : Nat.Prime 132929 := by norm_num

private theorem prime139177 : Nat.Prime 139177 := by norm_num

private theorem prime140779 : Nat.Prime 140779 := by norm_num

private theorem prime145139 : Nat.Prime 145139 := by norm_num

private theorem prime148331 : Nat.Prime 148331 := by norm_num

private theorem prime149771 : Nat.Prime 149771 := by norm_num

private theorem prime153371 : Nat.Prime 153371 := by norm_num

private theorem prime155299 : Nat.Prime 155299 := by norm_num

private theorem prime155851 : Nat.Prime 155851 := by norm_num

private theorem prime163673 : Nat.Prime 163673 := by norm_num

private theorem prime166561 : Nat.Prime 166561 := by norm_num

private theorem prime172283 : Nat.Prime 172283 := by norm_num

private theorem prime174617 : Nat.Prime 174617 := by norm_num

private theorem prime174763 : Nat.Prime 174763 := by norm_num

private theorem prime182209 : Nat.Prime 182209 := by norm_num

private theorem prime196579 : Nat.Prime 196579 := by norm_num

private theorem prime206233 : Nat.Prime 206233 := by norm_num

private theorem prime214507 : Nat.Prime 214507 := by norm_num

private theorem prime220243 : Nat.Prime 220243 := by norm_num

private theorem prime224737 : Nat.Prime 224737 := by norm_num

private theorem prime224771 : Nat.Prime 224771 := by norm_num

private theorem prime227219 : Nat.Prime 227219 := by norm_num

private theorem prime228281 : Nat.Prime 228281 := by norm_num

private theorem prime228577 : Nat.Prime 228577 := by norm_num

private theorem prime244219 : Nat.Prime 244219 := by norm_num

private theorem prime247531 : Nat.Prime 247531 := by norm_num

private theorem prime256313 : Nat.Prime 256313 := by norm_num

private theorem prime274081 : Nat.Prime 274081 := by norm_num

private theorem prime274867 : Nat.Prime 274867 := by norm_num

private theorem prime278353 : Nat.Prime 278353 := by norm_num

private theorem prime284689 : Nat.Prime 284689 := by norm_num

private theorem prime294923 : Nat.Prime 294923 := by norm_num

private theorem prime297371 : Nat.Prime 297371 := by norm_num


private theorem rule15 {P : Finset ℕ} (h : Rules 15 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g331 : 331 ∈ P := h.two 331 prime331 (by decide) (by decide +kernel)
  have g83 : 83 ∈ P := h.edge 83 331 prime83 (by decide) g331 (by decide)
  exact (by decide : 41 ≠ 83) (h.unique 7 41 83 prime7 (by decide) g41 g83 (by decide) (by decide))


private theorem rule17 {P : Finset ℕ} (h : Rules 17 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g43691 : 43691 ∈ P := h.two 43691 prime43691 (by decide) (by decide +kernel)
  have g331 : 331 ∈ P := h.edge 331 43691 prime331 (by decide) g43691 (by decide)
  have g83 : 83 ∈ P := h.edge 83 331 prime83 (by decide) g331 (by decide)
  exact (by decide : 41 ≠ 83) (h.unique 7 41 83 prime7 (by decide) g41 g83 (by decide) (by decide))


private theorem rule19 {P : Finset ℕ} (h : Rules 19 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g174763 : 174763 ∈ P := h.two 174763 prime174763 (by decide) (by decide +kernel)
  have g43691 : 43691 ∈ P := h.edge 43691 174763 prime43691 (by decide) g174763 (by decide)
  have g331 : 331 ∈ P := h.edge 331 43691 prime331 (by decide) g43691 (by decide)
  have g83 : 83 ∈ P := h.edge 83 331 prime83 (by decide) g331 (by decide)
  exact (by decide : 41 ≠ 83) (h.unique 7 41 83 prime7 (by decide) g41 g83 (by decide) (by decide))


private theorem rule25 {P : Finset ℕ} (h : Rules 25 P) : False := by
  have g4051 : 4051 ∈ P := h.two 4051 prime4051 (by decide) (by decide +kernel)
  have g1013 : 1013 ∈ P := h.edge 1013 4051 prime1013 (by decide) g4051 (by decide)
  exact h.square 13 1013 prime13 (by decide) g1013 (by decide)


private theorem rule27 {P : Finset ℕ} (h : Rules 27 P) : False := by
  have g19 : 19 ∈ P := h.two 19 prime19 (by decide) (by decide +kernel)
  have g87211 : 87211 ∈ P := h.two 87211 prime87211 (by decide) (by decide +kernel)
  have g21803 : 21803 ∈ P := h.edge 21803 87211 prime21803 (by decide) g87211 (by decide)
  have g79 : 79 ∈ P := h.edge 79 21803 prime79 (by decide) g21803 (by decide)
  exact (by decide : 19 ≠ 79) (h.unique 5 19 79 prime5 (by decide) g19 g79 (by decide) (by decide))


private theorem rule33 {P : Finset ℕ} (h : Rules 33 P) : False := by
  have g20857 : 20857 ∈ P := h.two 20857 prime20857 (by decide) (by decide +kernel)
  have g10429 : 10429 ∈ P := h.edge 10429 20857 prime10429 (by decide) g20857 (by decide)
  have g149 : 149 ∈ P := h.edge 149 10429 prime149 (by decide) g10429 (by decide)
  exact h.square 5 149 prime5 (by decide) g149 (by decide)


private theorem rule35 {P : Finset ℕ} (h : Rules 35 P) : False := by
  have g43 : 43 ∈ P := h.two 43 prime43 (by decide) (by decide +kernel)
  exact h.noTwo 11 43 prime11 (by decide) g43 (by decide +kernel) (by decide)


private theorem rule37 {P : Finset ℕ} (h : Rules 37 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g1777 : 1777 ∈ P := h.two 1777 prime1777 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 1777) (h.unique 7 41 1777 prime7 (by decide) g41 g1777 (by decide) (by decide))


private theorem rule41 {P : Finset ℕ} (h : Rules 41 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g83 : 83 ∈ P := h.two 83 prime83 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 83) (h.unique 7 41 83 prime7 (by decide) g41 g83 (by decide) (by decide))


private theorem rule59 {P : Finset ℕ} (h : Rules 59 P) : False := by
  have g37171 : 37171 ∈ P := h.two 37171 prime37171 (by decide) (by decide +kernel)
  have g9293 : 9293 ∈ P := h.edge 9293 37171 prime9293 (by decide) g37171 (by decide)
  have g1549 : 1549 ∈ P := h.edge 1549 9293 prime1549 (by decide) g9293 (by decide)
  exact h.square 5 1549 prime5 (by decide) g1549 (by decide)


private theorem rule63 {P : Finset ℕ} (h : Rules 63 P) : False := by
  have g19 : 19 ∈ P := h.two 19 prime19 (by decide) (by decide +kernel)
  have g5419 : 5419 ∈ P := h.two 5419 prime5419 (by decide) (by decide +kernel)
  exact (by decide : 19 ≠ 5419) (h.unique 5 19 5419 prime5 (by decide) g19 g5419 (by decide) (by decide))


private theorem rule65 {P : Finset ℕ} (h : Rules 65 P) : False := by
  have g131 : 131 ∈ P := h.two 131 prime131 (by decide) (by decide +kernel)
  exact h.noTwo 11 131 prime11 (by decide) g131 (by decide +kernel) (by decide)


private theorem rule69 {P : Finset ℕ} (h : Rules 69 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g139 : 139 ∈ P := h.two 139 prime139 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 139) (h.unique 7 41 139 prime7 (by decide) g41 g139 (by decide) (by decide))


private theorem rule77 {P : Finset ℕ} (h : Rules 77 P) : False := by
  have g78233 : 78233 ∈ P := h.two 78233 prime78233 (by decide) (by decide +kernel)
  have g617 : 617 ∈ P := h.two 617 prime617 (by decide) (by decide +kernel)
  have g103 : 103 ∈ P := h.edge 103 617 prime103 (by decide) g617 (by decide)
  exact (by decide : 78233 ≠ 103) (h.unique 13 78233 103 prime13 (by decide) g78233 g103 (by decide) (by decide))


private theorem rule83 {P : Finset ℕ} (h : Rules 83 P) : False := by
  have g499 : 499 ∈ P := h.two 499 prime499 (by decide) (by decide +kernel)
  exact h.square 5 499 prime5 (by decide) g499 (by decide)


private theorem rule91 {P : Finset ℕ} (h : Rules 91 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g224771 : 224771 ∈ P := h.two 224771 prime224771 (by decide) (by decide +kernel)
  have g18731 : 18731 ∈ P := h.edge 18731 224771 prime18731 (by decide) g224771 (by decide)
  exact (by decide : 41 ≠ 18731) (h.unique 7 41 18731 prime7 (by decide) g41 g18731 (by decide) (by decide))


private theorem rule97 {P : Finset ℕ} (h : Rules 97 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g1553 : 1553 ∈ P := h.two 1553 prime1553 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 1553) (h.unique 7 41 1553 prime7 (by decide) g41 g1553 (by decide) (by decide))


private theorem rule107 {P : Finset ℕ} (h : Rules 107 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g643 : 643 ∈ P := h.two 643 prime643 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 643) (h.unique 7 41 643 prime7 (by decide) g41 g643 (by decide) (by decide))


private theorem rule113 {P : Finset ℕ} (h : Rules 113 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g48817 : 48817 ∈ P := h.two 48817 prime48817 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 48817) (h.unique 7 41 48817 prime7 (by decide) g41 g48817 (by decide) (by decide))


private theorem rule117 {P : Finset ℕ} (h : Rules 117 P) : False := by
  have g2731 : 2731 ∈ P := h.two 2731 prime2731 (by decide) (by decide +kernel)
  have g683 : 683 ∈ P := h.edge 683 2731 prime683 (by decide) g2731 (by decide)
  exact h.noTwo 19 683 prime19 (by decide) g683 (by decide +kernel) (by decide)


private theorem rule121 {P : Finset ℕ} (h : Rules 121 P) : False := by
  have g683 : 683 ∈ P := h.two 683 prime683 (by decide) (by decide +kernel)
  have g117371 : 117371 ∈ P := h.two 117371 prime117371 (by decide) (by decide +kernel)
  have g9781 : 9781 ∈ P := h.edge 9781 117371 prime9781 (by decide) g117371 (by decide)
  have g73 : 73 ∈ P := h.edge 73 9781 prime73 (by decide) g9781 (by decide)
  have g37 : 37 ∈ P := h.edge 37 73 prime37 (by decide) g73 (by decide)
  exact (by decide : 683 ≠ 37) (h.unique 19 683 37 prime19 (by decide) g683 g37 (by decide) (by decide))


private theorem rule131 {P : Finset ℕ} (h : Rules 131 P) : False := by
  have g1049 : 1049 ∈ P := h.two 1049 prime1049 (by decide) (by decide +kernel)
  exact h.square 5 1049 prime5 (by decide) g1049 (by decide)


private theorem rule143 {P : Finset ℕ} (h : Rules 143 P) : False := by
  have g2731 : 2731 ∈ P := h.two 2731 prime2731 (by decide) (by decide +kernel)
  exact h.noTwo 683 2731 prime683 (by decide) g2731 (by decide +kernel) (by decide)


private theorem rule149 {P : Finset ℕ} (h : Rules 149 P) : False := by
  have g1193 : 1193 ∈ P := h.two 1193 prime1193 (by decide) (by decide +kernel)
  have g199 : 199 ∈ P := h.edge 199 1193 prime199 (by decide) g1193 (by decide)
  exact h.square 5 199 prime5 (by decide) g199 (by decide)


private theorem rule155 {P : Finset ℕ} (h : Rules 155 P) : False := by
  have g11161 : 11161 ∈ P := h.two 11161 prime11161 (by decide) (by decide +kernel)
  have g5581 : 5581 ∈ P := h.edge 5581 11161 prime5581 (by decide) g11161 (by decide)
  have g2791 : 2791 ∈ P := h.edge 2791 5581 prime2791 (by decide) g5581 (by decide)
  have g349 : 349 ∈ P := h.edge 349 2791 prime349 (by decide) g2791 (by decide)
  exact h.square 5 349 prime5 (by decide) g349 (by decide)


private theorem rule157 {P : Finset ℕ} (h : Rules 157 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g15073 : 15073 ∈ P := h.two 15073 prime15073 (by decide) (by decide +kernel)
  have g7537 : 7537 ∈ P := h.edge 7537 15073 prime7537 (by decide) g15073 (by decide)
  have g3769 : 3769 ∈ P := h.edge 3769 7537 prime3769 (by decide) g7537 (by decide)
  have g13 : 13 ∈ P := h.edge 13 3769 prime13 (by decide) g3769 (by decide)
  exact (by decide : 41 ≠ 13) (h.unique 7 41 13 prime7 (by decide) g41 g13 (by decide) (by decide))


private theorem rule159 {P : Finset ℕ} (h : Rules 159 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g6043 : 6043 ∈ P := h.two 6043 prime6043 (by decide) (by decide +kernel)
  have g1511 : 1511 ∈ P := h.edge 1511 6043 prime1511 (by decide) g6043 (by decide)
  exact (by decide : 41 ≠ 1511) (h.unique 7 41 1511 prime7 (by decide) g41 g1511 (by decide) (by decide))


private theorem rule201 {P : Finset ℕ} (h : Rules 201 P) : False := by
  have g9649 : 9649 ∈ P := h.two 9649 prime9649 (by decide) (by decide +kernel)
  exact h.square 5 9649 prime5 (by decide) g9649 (by decide)


private theorem rule213 {P : Finset ℕ} (h : Rules 213 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g102241 : 102241 ∈ P := h.two 102241 prime102241 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 102241) (h.unique 7 41 102241 prime7 (by decide) g41 g102241 (by decide) (by decide))


private theorem rule227 {P : Finset ℕ} (h : Rules 227 P) : False := by
  have g297371 : 297371 ∈ P := h.two 297371 prime297371 (by decide) (by decide +kernel)
  have g24781 : 24781 ∈ P := h.edge 24781 297371 prime24781 (by decide) g297371 (by decide)
  have g12391 : 12391 ∈ P := h.edge 12391 24781 prime12391 (by decide) g24781 (by decide)
  have g1549 : 1549 ∈ P := h.edge 1549 12391 prime1549 (by decide) g12391 (by decide)
  exact h.square 5 1549 prime5 (by decide) g1549 (by decide)


private theorem rule233 {P : Finset ℕ} (h : Rules 233 P) : False := by
  have g27961 : 27961 ∈ P := h.two 27961 prime27961 (by decide) (by decide +kernel)
  exact h.noThree 27961 g27961 (by decide)


private theorem rule253 {P : Finset ℕ} (h : Rules 253 P) : False := by
  have g4049 : 4049 ∈ P := h.two 4049 prime4049 (by decide) (by decide +kernel)
  exact h.square 5 4049 prime5 (by decide) g4049 (by decide)


private theorem rule261 {P : Finset ℕ} (h : Rules 261 P) : False := by
  have g19 : 19 ∈ P := h.two 19 prime19 (by decide) (by decide +kernel)
  have g59 : 59 ∈ P := h.two 59 prime59 (by decide) (by decide +kernel)
  exact (by decide : 19 ≠ 59) (h.unique 5 19 59 prime5 (by decide) g19 g59 (by decide) (by decide))


private theorem rule263 {P : Finset ℕ} (h : Rules 263 P) : False := by
  have g1579 : 1579 ∈ P := h.two 1579 prime1579 (by decide) (by decide +kernel)
  have g79 : 79 ∈ P := h.edge 79 1579 prime79 (by decide) g1579 (by decide)
  exact (by decide : 1579 ≠ 79) (h.unique 5 1579 79 prime5 (by decide) g1579 g79 (by decide) (by decide))


private theorem rule267 {P : Finset ℕ} (h : Rules 267 P) : False := by
  have g179 : 179 ∈ P := h.two 179 prime179 (by decide) (by decide +kernel)
  have g3739 : 3739 ∈ P := h.two 3739 prime3739 (by decide) (by decide +kernel)
  exact (by decide : 179 ≠ 3739) (h.unique 5 179 3739 prime5 (by decide) g179 g3739 (by decide) (by decide))


private theorem rule279 {P : Finset ℕ} (h : Rules 279 P) : False := by
  have g19 : 19 ∈ P := h.two 19 prime19 (by decide) (by decide +kernel)
  have g26227 : 26227 ∈ P := h.two 26227 prime26227 (by decide) (by decide +kernel)
  have g79 : 79 ∈ P := h.edge 79 26227 prime79 (by decide) g26227 (by decide)
  exact (by decide : 19 ≠ 79) (h.unique 5 19 79 prime5 (by decide) g19 g79 (by decide) (by decide))


private theorem rule283 {P : Finset ℕ} (h : Rules 283 P) : False := by
  have g1699 : 1699 ∈ P := h.two 1699 prime1699 (by decide) (by decide +kernel)
  exact h.square 5 1699 prime5 (by decide) g1699 (by decide)


private theorem rule293 {P : Finset ℕ} (h : Rules 293 P) : False := by
  have g587 : 587 ∈ P := h.two 587 prime587 (by decide) (by decide +kernel)
  exact h.square 7 587 prime7 (by decide) g587 (by decide)


private theorem rule299 {P : Finset ℕ} (h : Rules 299 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g2393 : 2393 ∈ P := h.two 2393 prime2393 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 2393) (h.unique 7 41 2393 prime7 (by decide) g41 g2393 (by decide) (by decide))


private theorem rule309 {P : Finset ℕ} (h : Rules 309 P) : False := by
  have g2473 : 2473 ∈ P := h.two 2473 prime2473 (by decide) (by decide +kernel)
  have g1237 : 1237 ∈ P := h.edge 1237 2473 prime1237 (by decide) g2473 (by decide)
  exact h.noTwo 619 1237 prime619 (by decide) g1237 (by decide +kernel) (by decide)


private theorem rule319 {P : Finset ℕ} (h : Rules 319 P) : False := by
  have g59 : 59 ∈ P := h.two 59 prime59 (by decide) (by decide +kernel)
  have g683 : 683 ∈ P := h.two 683 prime683 (by decide) (by decide +kernel)
  have g19 : 19 ∈ P := h.edge 19 683 prime19 (by decide) g683 (by decide)
  exact (by decide : 59 ≠ 19) (h.unique 5 59 19 prime5 (by decide) g59 g19 (by decide) (by decide))


private theorem rule329 {P : Finset ℕ} (h : Rules 329 P) : False := by
  have g43 : 43 ∈ P := h.two 43 prime43 (by decide) (by decide +kernel)
  have g659 : 659 ∈ P := h.two 659 prime659 (by decide) (by decide +kernel)
  exact (by decide : 43 ≠ 659) (h.unique 11 43 659 prime11 (by decide) g43 g659 (by decide) (by decide))


private theorem rule331 {P : Finset ℕ} (h : Rules 331 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g5297 : 5297 ∈ P := h.two 5297 prime5297 (by decide) (by decide +kernel)
  have g883 : 883 ∈ P := h.edge 883 5297 prime883 (by decide) g5297 (by decide)
  have g13 : 13 ∈ P := h.edge 13 883 prime13 (by decide) g883 (by decide)
  exact (by decide : 41 ≠ 13) (h.unique 7 41 13 prime7 (by decide) g41 g13 (by decide) (by decide))


private theorem rule335 {P : Finset ℕ} (h : Rules 335 P) : False := by
  have g93131 : 93131 ∈ P := h.two 93131 prime93131 (by decide) (by decide +kernel)
  have g199 : 199 ∈ P := h.edge 199 93131 prime199 (by decide) g93131 (by decide)
  exact h.square 5 199 prime5 (by decide) g199 (by decide)


private theorem rule337 {P : Finset ℕ} (h : Rules 337 P) : False := by
  have g21569 : 21569 ∈ P := h.two 21569 prime21569 (by decide) (by decide +kernel)
  have g719 : 719 ∈ P := h.edge 719 21569 prime719 (by decide) g21569 (by decide)
  exact (by decide : 21569 ≠ 719) (h.unique 5 21569 719 prime5 (by decide) g21569 g719 (by decide) (by decide))


private theorem rule365 {P : Finset ℕ} (h : Rules 365 P) : False := by
  have g1753 : 1753 ∈ P := h.two 1753 prime1753 (by decide) (by decide +kernel)
  have g877 : 877 ∈ P := h.edge 877 1753 prime877 (by decide) g1753 (by decide)
  have g439 : 439 ∈ P := h.edge 439 877 prime439 (by decide) g877 (by decide)
  exact h.noTwo 11 439 prime11 (by decide) g439 (by decide +kernel) (by decide)


private theorem rule367 {P : Finset ℕ} (h : Rules 367 P) : False := by
  have g19819 : 19819 ∈ P := h.two 19819 prime19819 (by decide) (by decide +kernel)
  have g2203 : 2203 ∈ P := h.two 2203 prime2203 (by decide) (by decide +kernel)
  have g19 : 19 ∈ P := h.edge 19 2203 prime19 (by decide) g2203 (by decide)
  exact (by decide : 19819 ≠ 19) (h.unique 5 19819 19 prime5 (by decide) g19819 g19 (by decide) (by decide))


private theorem rule373 {P : Finset ℕ} (h : Rules 373 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g60427 : 60427 ∈ P := h.two 60427 prime60427 (by decide) (by decide +kernel)
  have g15107 : 15107 ∈ P := h.edge 15107 60427 prime15107 (by decide) g60427 (by decide)
  have g1259 : 1259 ∈ P := h.edge 1259 15107 prime1259 (by decide) g15107 (by decide)
  exact (by decide : 41 ≠ 1259) (h.unique 7 41 1259 prime7 (by decide) g41 g1259 (by decide) (by decide))


private theorem rule377 {P : Finset ℕ} (h : Rules 377 P) : False := by
  have g59 : 59 ∈ P := h.two 59 prime59 (by decide) (by decide +kernel)
  have g2731 : 2731 ∈ P := h.two 2731 prime2731 (by decide) (by decide +kernel)
  have g683 : 683 ∈ P := h.edge 683 2731 prime683 (by decide) g2731 (by decide)
  have g19 : 19 ∈ P := h.edge 19 683 prime19 (by decide) g683 (by decide)
  exact (by decide : 59 ≠ 19) (h.unique 5 59 19 prime5 (by decide) g59 g19 (by decide) (by decide))


private theorem rule381 {P : Finset ℕ} (h : Rules 381 P) : False := by
  have g3049 : 3049 ∈ P := h.two 3049 prime3049 (by decide) (by decide +kernel)
  exact h.square 5 3049 prime5 (by decide) g3049 (by decide)


private theorem rule395 {P : Finset ℕ} (h : Rules 395 P) : False := by
  have g5531 : 5531 ∈ P := h.two 5531 prime5531 (by decide) (by decide +kernel)
  have g461 : 461 ∈ P := h.edge 461 5531 prime461 (by decide) g5531 (by decide)
  exact h.noTwo 11 461 prime11 (by decide) g461 (by decide +kernel) (by decide)


private theorem rule397 {P : Finset ℕ} (h : Rules 397 P) : False := by
  have g13499 : 13499 ∈ P := h.two 13499 prime13499 (by decide) (by decide +kernel)
  exact h.square 5 13499 prime5 (by decide) g13499 (by decide)


private theorem rule403 {P : Finset ℕ} (h : Rules 403 P) : False := by
  have g6449 : 6449 ∈ P := h.two 6449 prime6449 (by decide) (by decide +kernel)
  exact h.square 5 6449 prime5 (by decide) g6449 (by decide)


private theorem rule419 {P : Finset ℕ} (h : Rules 419 P) : False := by
  have g5867 : 5867 ∈ P := h.two 5867 prime5867 (by decide) (by decide +kernel)
  have g163 : 163 ∈ P := h.edge 163 5867 prime163 (by decide) g5867 (by decide)
  exact h.noThree 163 g163 (by decide)


private theorem rule421 {P : Finset ℕ} (h : Rules 421 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g4211 : 4211 ∈ P := h.two 4211 prime4211 (by decide) (by decide +kernel)
  have g13 : 13 ∈ P := h.edge 13 4211 prime13 (by decide) g4211 (by decide)
  exact (by decide : 41 ≠ 13) (h.unique 7 41 13 prime7 (by decide) g41 g13 (by decide) (by decide))


private theorem rule445 {P : Finset ℕ} (h : Rules 445 P) : False := by
  have g7121 : 7121 ∈ P := h.two 7121 prime7121 (by decide) (by decide +kernel)
  have g1187 : 1187 ∈ P := h.edge 1187 7121 prime1187 (by decide) g7121 (by decide)
  exact h.noTwo 11 1187 prime11 (by decide) g1187 (by decide +kernel) (by decide)


private theorem rule461 {P : Finset ℕ} (h : Rules 461 P) : False := by
  have g110641 : 110641 ∈ P := h.two 110641 prime110641 (by decide) (by decide +kernel)
  exact h.square 7 110641 prime7 (by decide) g110641 (by decide)


private theorem rule473 {P : Finset ℕ} (h : Rules 473 P) : False := by
  have g683 : 683 ∈ P := h.two 683 prime683 (by decide) (by decide +kernel)
  have g19 : 19 ∈ P := h.edge 19 683 prime19 (by decide) g683 (by decide)
  have g947 : 947 ∈ P := h.two 947 prime947 (by decide) (by decide +kernel)
  have g79 : 79 ∈ P := h.edge 79 947 prime79 (by decide) g947 (by decide)
  exact (by decide : 19 ≠ 79) (h.unique 5 19 79 prime5 (by decide) g19 g79 (by decide) (by decide))


private theorem rule479 {P : Finset ℕ} (h : Rules 479 P) : False := by
  have g3833 : 3833 ∈ P := h.two 3833 prime3833 (by decide) (by decide +kernel)
  have g38321 : 38321 ∈ P := h.two 38321 prime38321 (by decide) (by decide +kernel)
  have g2129 : 2129 ∈ P := h.edge 2129 38321 prime2129 (by decide) g38321 (by decide)
  exact (by decide : 3833 ≠ 2129) (h.unique 71 3833 2129 prime71 (by decide) g3833 g2129 (by decide) (by decide))


private theorem rule499 {P : Finset ℕ} (h : Rules 499 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g163673 : 163673 ∈ P := h.two 163673 prime163673 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 163673) (h.unique 7 41 163673 prime7 (by decide) g41 g163673 (by decide) (by decide))


private theorem rule505 {P : Finset ℕ} (h : Rules 505 P) : False := by
  have g8081 : 8081 ∈ P := h.two 8081 prime8081 (by decide) (by decide +kernel)
  have g449 : 449 ∈ P := h.edge 449 8081 prime449 (by decide) g8081 (by decide)
  exact h.square 5 449 prime5 (by decide) g449 (by decide)


private theorem rule511 {P : Finset ℕ} (h : Rules 511 P) : False := by
  have g43 : 43 ∈ P := h.two 43 prime43 (by decide) (by decide +kernel)
  have g1753 : 1753 ∈ P := h.two 1753 prime1753 (by decide) (by decide +kernel)
  have g877 : 877 ∈ P := h.edge 877 1753 prime877 (by decide) g1753 (by decide)
  have g439 : 439 ∈ P := h.edge 439 877 prime439 (by decide) g877 (by decide)
  exact (by decide : 43 ≠ 439) (h.unique 11 43 439 prime11 (by decide) g43 g439 (by decide) (by decide))


private theorem rule517 {P : Finset ℕ} (h : Rules 517 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g220243 : 220243 ∈ P := h.two 220243 prime220243 (by decide) (by decide +kernel)
  have g55061 : 55061 ∈ P := h.edge 55061 220243 prime55061 (by decide) g220243 (by decide)
  exact (by decide : 41 ≠ 55061) (h.unique 7 41 55061 prime7 (by decide) g41 g55061 (by decide) (by decide))


private theorem rule529 {P : Finset ℕ} (h : Rules 529 P) : False := by
  have g17987 : 17987 ∈ P := h.two 17987 prime17987 (by decide) (by decide +kernel)
  have g1499 : 1499 ∈ P := h.edge 1499 17987 prime1499 (by decide) g17987 (by decide)
  exact h.square 5 1499 prime5 (by decide) g1499 (by decide)


private theorem rule537 {P : Finset ℕ} (h : Rules 537 P) : False := by
  have g13963 : 13963 ∈ P := h.two 13963 prime13963 (by decide) (by decide +kernel)
  have g3491 : 3491 ∈ P := h.edge 3491 13963 prime3491 (by decide) g13963 (by decide)
  have g97 : 97 ∈ P := h.edge 97 3491 prime97 (by decide) g3491 (by decide)
  exact h.square 7 97 prime7 (by decide) g97 (by decide)


private theorem rule541 {P : Finset ℕ} (h : Rules 541 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g86561 : 86561 ∈ P := h.two 86561 prime86561 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 86561) (h.unique 7 41 86561 prime7 (by decide) g41 g86561 (by decide) (by decide))


private theorem rule543 {P : Finset ℕ} (h : Rules 543 P) : False := by
  have g3259 : 3259 ∈ P := h.two 3259 prime3259 (by decide) (by decide +kernel)
  have g163 : 163 ∈ P := h.edge 163 3259 prime163 (by decide) g3259 (by decide)
  exact h.noThree 163 g163 (by decide)


private theorem rule545 {P : Finset ℕ} (h : Rules 545 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g1091 : 1091 ∈ P := h.two 1091 prime1091 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 1091) (h.unique 7 41 1091 prime7 (by decide) g41 g1091 (by decide) (by decide))


private theorem rule557 {P : Finset ℕ} (h : Rules 557 P) : False := by
  have g124769 : 124769 ∈ P := h.two 124769 prime124769 (by decide) (by decide +kernel)
  have g4159 : 4159 ∈ P := h.edge 4159 124769 prime4159 (by decide) g124769 (by decide)
  exact (by decide : 124769 ≠ 4159) (h.unique 5 124769 4159 prime5 (by decide) g124769 g4159 (by decide) (by decide))


private theorem rule569 {P : Finset ℕ} (h : Rules 569 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g10243 : 10243 ∈ P := h.two 10243 prime10243 (by decide) (by decide +kernel)
  have g13 : 13 ∈ P := h.edge 13 10243 prime13 (by decide) g10243 (by decide)
  exact (by decide : 41 ≠ 13) (h.unique 7 41 13 prime7 (by decide) g41 g13 (by decide) (by decide))


private theorem rule577 {P : Finset ℕ} (h : Rules 577 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g75011 : 75011 ∈ P := h.two 75011 prime75011 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 75011) (h.unique 7 41 75011 prime7 (by decide) g41 g75011 (by decide) (by decide))


private theorem rule579 {P : Finset ℕ} (h : Rules 579 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g92641 : 92641 ∈ P := h.two 92641 prime92641 (by decide) (by decide +kernel)
  have g4211 : 4211 ∈ P := h.edge 4211 92641 prime4211 (by decide) g92641 (by decide)
  have g13 : 13 ∈ P := h.edge 13 4211 prime13 (by decide) g4211 (by decide)
  exact (by decide : 41 ≠ 13) (h.unique 7 41 13 prime7 (by decide) g41 g13 (by decide) (by decide))


private theorem rule607 {P : Finset ℕ} (h : Rules 607 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g115331 : 115331 ∈ P := h.two 115331 prime115331 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 115331) (h.unique 7 41 115331 prime7 (by decide) g41 g115331 (by decide) (by decide))


private theorem rule609 {P : Finset ℕ} (h : Rules 609 P) : False := by
  have g59 : 59 ∈ P := h.two 59 prime59 (by decide) (by decide +kernel)
  have g5419 : 5419 ∈ P := h.two 5419 prime5419 (by decide) (by decide +kernel)
  exact (by decide : 59 ≠ 5419) (h.unique 5 59 5419 prime5 (by decide) g59 g5419 (by decide) (by decide))


private theorem rule617 {P : Finset ℕ} (h : Rules 617 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g4937 : 4937 ∈ P := h.two 4937 prime4937 (by decide) (by decide +kernel)
  have g823 : 823 ∈ P := h.edge 823 4937 prime823 (by decide) g4937 (by decide)
  have g103 : 103 ∈ P := h.edge 103 823 prime103 (by decide) g823 (by decide)
  have g13 : 13 ∈ P := h.edge 13 103 prime13 (by decide) g103 (by decide)
  exact (by decide : 41 ≠ 13) (h.unique 7 41 13 prime7 (by decide) g41 g13 (by decide) (by decide))


private theorem rule623 {P : Finset ℕ} (h : Rules 623 P) : False := by
  have g179 : 179 ∈ P := h.two 179 prime179 (by decide) (by decide +kernel)
  have g59809 : 59809 ∈ P := h.two 59809 prime59809 (by decide) (by decide +kernel)
  exact (by decide : 179 ≠ 59809) (h.unique 5 179 59809 prime5 (by decide) g179 g59809 (by decide) (by decide))


private theorem rule635 {P : Finset ℕ} (h : Rules 635 P) : False := by
  have g85091 : 85091 ∈ P := h.two 85091 prime85091 (by decide) (by decide +kernel)
  have g1013 : 1013 ∈ P := h.edge 1013 85091 prime1013 (by decide) g85091 (by decide)
  exact h.square 13 1013 prime13 (by decide) g1013 (by decide)


private theorem rule641 {P : Finset ℕ} (h : Rules 641 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g32051 : 32051 ∈ P := h.two 32051 prime32051 (by decide) (by decide +kernel)
  have g2671 : 2671 ∈ P := h.edge 2671 32051 prime2671 (by decide) g32051 (by decide)
  have g167 : 167 ∈ P := h.edge 167 2671 prime167 (by decide) g2671 (by decide)
  exact (by decide : 41 ≠ 167) (h.unique 7 41 167 prime7 (by decide) g41 g167 (by decide) (by decide))


private theorem rule657 {P : Finset ℕ} (h : Rules 657 P) : False := by
  have g19 : 19 ∈ P := h.two 19 prime19 (by decide) (by decide +kernel)
  have g1753 : 1753 ∈ P := h.two 1753 prime1753 (by decide) (by decide +kernel)
  have g877 : 877 ∈ P := h.edge 877 1753 prime877 (by decide) g1753 (by decide)
  have g439 : 439 ∈ P := h.edge 439 877 prime439 (by decide) g877 (by decide)
  exact (by decide : 19 ≠ 439) (h.unique 5 19 439 prime5 (by decide) g19 g439 (by decide) (by decide))


private theorem rule659 {P : Finset ℕ} (h : Rules 659 P) : False := by
  have g284689 : 284689 ∈ P := h.two 284689 prime284689 (by decide) (by decide +kernel)
  exact h.square 7 284689 prime7 (by decide) g284689 (by decide)


private theorem rule661 {P : Finset ℕ} (h : Rules 661 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g206233 : 206233 ∈ P := h.two 206233 prime206233 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 206233) (h.unique 7 41 206233 prime7 (by decide) g41 g206233 (by decide) (by decide))


private theorem rule669 {P : Finset ℕ} (h : Rules 669 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g247531 : 247531 ∈ P := h.two 247531 prime247531 (by decide) (by decide +kernel)
  have g3257 : 3257 ∈ P := h.edge 3257 247531 prime3257 (by decide) g247531 (by decide)
  have g181 : 181 ∈ P := h.edge 181 3257 prime181 (by decide) g3257 (by decide)
  exact (by decide : 41 ≠ 181) (h.unique 7 41 181 prime7 (by decide) g41 g181 (by decide) (by decide))


private theorem rule671 {P : Finset ℕ} (h : Rules 671 P) : False := by
  have g48313 : 48313 ∈ P := h.two 48313 prime48313 (by decide) (by decide +kernel)
  exact h.square 7 48313 prime7 (by decide) g48313 (by decide)


private theorem rule685 {P : Finset ℕ} (h : Rules 685 P) : False := by
  have g15619 : 15619 ∈ P := h.two 15619 prime15619 (by decide) (by decide +kernel)
  exact h.noTwo 11 15619 prime11 (by decide) g15619 (by decide +kernel) (by decide)


private theorem rule713 {P : Finset ℕ} (h : Rules 713 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g1427 : 1427 ∈ P := h.two 1427 prime1427 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 1427) (h.unique 7 41 1427 prime7 (by decide) g41 g1427 (by decide) (by decide))


private theorem rule723 {P : Finset ℕ} (h : Rules 723 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g4339 : 4339 ∈ P := h.two 4339 prime4339 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 4339) (h.unique 7 41 4339 prime7 (by decide) g41 g4339 (by decide) (by decide))


private theorem rule727 {P : Finset ℕ} (h : Rules 727 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g11633 : 11633 ∈ P := h.two 11633 prime11633 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 11633) (h.unique 7 41 11633 prime7 (by decide) g41 g11633 (by decide) (by decide))


private theorem rule751 {P : Finset ℕ} (h : Rules 751 P) : False := by
  have g274867 : 274867 ∈ P := h.two 274867 prime274867 (by decide) (by decide +kernel)
  have g6247 : 6247 ∈ P := h.edge 6247 274867 prime6247 (by decide) g274867 (by decide)
  exact (by decide : 274867 ≠ 6247) (h.unique 11 274867 6247 prime11 (by decide) g274867 g6247 (by decide) (by decide))


private theorem rule755 {P : Finset ℕ} (h : Rules 755 P) : False := by
  have g54361 : 54361 ∈ P := h.two 54361 prime54361 (by decide) (by decide +kernel)
  exact h.noTwo 11 54361 prime11 (by decide) g54361 (by decide +kernel) (by decide)


private theorem rule769 {P : Finset ℕ} (h : Rules 769 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g36913 : 36913 ∈ P := h.two 36913 prime36913 (by decide) (by decide +kernel)
  have g18457 : 18457 ∈ P := h.edge 18457 36913 prime18457 (by decide) g36913 (by decide)
  have g839 : 839 ∈ P := h.edge 839 18457 prime839 (by decide) g18457 (by decide)
  exact (by decide : 41 ≠ 839) (h.unique 7 41 839 prime7 (by decide) g41 g839 (by decide) (by decide))


private theorem rule793 {P : Finset ℕ} (h : Rules 793 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g50753 : 50753 ∈ P := h.two 50753 prime50753 (by decide) (by decide +kernel)
  have g769 : 769 ∈ P := h.edge 769 50753 prime769 (by decide) g50753 (by decide)
  exact (by decide : 41 ≠ 769) (h.unique 7 41 769 prime7 (by decide) g41 g769 (by decide) (by decide))


private theorem rule803 {P : Finset ℕ} (h : Rules 803 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g11243 : 11243 ∈ P := h.two 11243 prime11243 (by decide) (by decide +kernel)
  have g937 : 937 ∈ P := h.edge 937 11243 prime937 (by decide) g11243 (by decide)
  exact (by decide : 41 ≠ 937) (h.unique 7 41 937 prime7 (by decide) g41 g937 (by decide) (by decide))


private theorem rule807 {P : Finset ℕ} (h : Rules 807 P) : False := by
  have g11299 : 11299 ∈ P := h.two 11299 prime11299 (by decide) (by decide +kernel)
  exact h.square 5 11299 prime5 (by decide) g11299 (by decide)


private theorem rule809 {P : Finset ℕ} (h : Rules 809 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g19417 : 19417 ∈ P := h.two 19417 prime19417 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 19417) (h.unique 7 41 19417 prime7 (by decide) g41 g19417 (by decide) (by decide))


private theorem rule815 {P : Finset ℕ} (h : Rules 815 P) : False := by
  have g148331 : 148331 ∈ P := h.two 148331 prime148331 (by decide) (by decide +kernel)
  have g263 : 263 ∈ P := h.edge 263 148331 prime263 (by decide) g148331 (by decide)
  exact h.noTwo 11 263 prime11 (by decide) g263 (by decide +kernel) (by decide)


private theorem rule821 {P : Finset ℕ} (h : Rules 821 P) : False := by
  have g6569 : 6569 ∈ P := h.two 6569 prime6569 (by decide) (by decide +kernel)
  have g73 : 73 ∈ P := h.edge 73 6569 prime73 (by decide) g6569 (by decide)
  have g37 : 37 ∈ P := h.edge 37 73 prime37 (by decide) g73 (by decide)
  have g19 : 19 ∈ P := h.edge 19 37 prime19 (by decide) g37 (by decide)
  exact (by decide : 6569 ≠ 19) (h.unique 5 6569 19 prime5 (by decide) g6569 g19 (by decide) (by decide))


private theorem rule841 {P : Finset ℕ} (h : Rules 841 P) : False := by
  have g114377 : 114377 ∈ P := h.two 114377 prime114377 (by decide) (by decide +kernel)
  have g1733 : 1733 ∈ P := h.edge 1733 114377 prime1733 (by decide) g114377 (by decide)
  exact h.square 17 1733 prime17 (by decide) g1733 (by decide)


private theorem rule869 {P : Finset ℕ} (h : Rules 869 P) : False := by
  have g27809 : 27809 ∈ P := h.two 27809 prime27809 (by decide) (by decide +kernel)
  have g140779 : 140779 ∈ P := h.two 140779 prime140779 (by decide) (by decide +kernel)
  exact (by decide : 27809 ≠ 140779) (h.unique 5 27809 140779 prime5 (by decide) g27809 g140779 (by decide) (by decide))


private theorem rule877 {P : Finset ℕ} (h : Rules 877 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g29819 : 29819 ∈ P := h.two 29819 prime29819 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 29819) (h.unique 7 41 29819 prime7 (by decide) g41 g29819 (by decide) (by decide))


private theorem rule881 {P : Finset ℕ} (h : Rules 881 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g149771 : 149771 ∈ P := h.two 149771 prime149771 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 149771) (h.unique 7 41 149771 prime7 (by decide) g41 g149771 (by decide) (by decide))


private theorem rule883 {P : Finset ℕ} (h : Rules 883 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g294923 : 294923 ∈ P := h.two 294923 prime294923 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 294923) (h.unique 7 41 294923 prime7 (by decide) g41 g294923 (by decide) (by decide))


private theorem rule887 {P : Finset ℕ} (h : Rules 887 P) : False := by
  have g5323 : 5323 ∈ P := h.two 5323 prime5323 (by decide) (by decide +kernel)
  exact h.square 11 5323 prime11 (by decide) g5323 (by decide)


private theorem rule895 {P : Finset ℕ} (h : Rules 895 P) : False := by
  have g14321 : 14321 ∈ P := h.two 14321 prime14321 (by decide) (by decide +kernel)
  exact h.noTwo 11 14321 prime11 (by decide) g14321 (by decide +kernel) (by decide)


private theorem rule899 {P : Finset ℕ} (h : Rules 899 P) : False := by
  have g59 : 59 ∈ P := h.two 59 prime59 (by decide) (by decide +kernel)
  have g21577 : 21577 ∈ P := h.two 21577 prime21577 (by decide) (by decide +kernel)
  have g10789 : 10789 ∈ P := h.edge 10789 21577 prime10789 (by decide) g21577 (by decide)
  exact (by decide : 59 ≠ 10789) (h.unique 5 59 10789 prime5 (by decide) g59 g10789 (by decide) (by decide))


private theorem rule903 {P : Finset ℕ} (h : Rules 903 P) : False := by
  have g43 : 43 ∈ P := h.two 43 prime43 (by decide) (by decide +kernel)
  have g1033 : 1033 ∈ P := h.two 1033 prime1033 (by decide) (by decide +kernel)
  exact (by decide : 43 ≠ 1033) (h.unique 11 43 1033 prime11 (by decide) g43 g1033 (by decide) (by decide))


private theorem rule909 {P : Finset ℕ} (h : Rules 909 P) : False := by
  have g9091 : 9091 ∈ P := h.two 9091 prime9091 (by decide) (by decide +kernel)
  have g2273 : 2273 ∈ P := h.edge 2273 9091 prime2273 (by decide) g9091 (by decide)
  have g379 : 379 ∈ P := h.edge 379 2273 prime379 (by decide) g2273 (by decide)
  exact h.noTwo 19 379 prime19 (by decide) g379 (by decide +kernel) (by decide)


private theorem rule933 {P : Finset ℕ} (h : Rules 933 P) : False := by
  have g121291 : 121291 ∈ P := h.two 121291 prime121291 (by decide) (by decide +kernel)
  have g30323 : 30323 ∈ P := h.edge 30323 121291 prime30323 (by decide) g121291 (by decide)
  exact h.square 19 30323 prime19 (by decide) g30323 (by decide)


private theorem rule947 {P : Finset ℕ} (h : Rules 947 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g13259 : 13259 ∈ P := h.two 13259 prime13259 (by decide) (by decide +kernel)
  have g13 : 13 ∈ P := h.edge 13 13259 prime13 (by decide) g13259 (by decide)
  exact (by decide : 41 ≠ 13) (h.unique 7 41 13 prime7 (by decide) g41 g13 (by decide) (by decide))


private theorem rule949 {P : Finset ℕ} (h : Rules 949 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g182209 : 182209 ∈ P := h.two 182209 prime182209 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 182209) (h.unique 7 41 182209 prime7 (by decide) g41 g182209 (by decide) (by decide))


private theorem rule959 {P : Finset ℕ} (h : Rules 959 P) : False := by
  have g43 : 43 ∈ P := h.two 43 prime43 (by decide) (by decide +kernel)
  have g15619 : 15619 ∈ P := h.two 15619 prime15619 (by decide) (by decide +kernel)
  exact (by decide : 43 ≠ 15619) (h.unique 11 43 15619 prime11 (by decide) g43 g15619 (by decide) (by decide))


private theorem rule965 {P : Finset ℕ} (h : Rules 965 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g1931 : 1931 ∈ P := h.two 1931 prime1931 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 1931) (h.unique 7 41 1931 prime7 (by decide) g41 g1931 (by decide) (by decide))


private theorem rule973 {P : Finset ℕ} (h : Rules 973 P) : False := by
  have g15569 : 15569 ∈ P := h.two 15569 prime15569 (by decide) (by decide +kernel)
  have g173 : 173 ∈ P := h.edge 173 15569 prime173 (by decide) g15569 (by decide)
  have g29 : 29 ∈ P := h.edge 29 173 prime29 (by decide) g173 (by decide)
  exact (by decide : 15569 ≠ 29) (h.unique 5 15569 29 prime5 (by decide) g15569 g29 (by decide) (by decide))


private theorem rule977 {P : Finset ℕ} (h : Rules 977 P) : False := by
  have g7817 : 7817 ∈ P := h.two 7817 prime7817 (by decide) (by decide +kernel)
  have g1303 : 1303 ∈ P := h.edge 1303 7817 prime1303 (by decide) g7817 (by decide)
  have g163 : 163 ∈ P := h.edge 163 1303 prime163 (by decide) g1303 (by decide)
  exact h.noThree 163 g163 (by decide)


private theorem rule979 {P : Finset ℕ} (h : Rules 979 P) : False := by
  have g179 : 179 ∈ P := h.two 179 prime179 (by decide) (by decide +kernel)
  have g683 : 683 ∈ P := h.two 683 prime683 (by decide) (by decide +kernel)
  have g19 : 19 ∈ P := h.edge 19 683 prime19 (by decide) g683 (by decide)
  exact (by decide : 179 ≠ 19) (h.unique 5 179 19 prime5 (by decide) g179 g19 (by decide) (by decide))


private theorem rule981 {P : Finset ℕ} (h : Rules 981 P) : False := by
  have g19 : 19 ∈ P := h.two 19 prime19 (by decide) (by decide +kernel)
  have g17659 : 17659 ∈ P := h.two 17659 prime17659 (by decide) (by decide +kernel)
  exact (by decide : 19 ≠ 17659) (h.unique 5 19 17659 prime5 (by decide) g19 g17659 (by decide) (by decide))


private theorem rule989 {P : Finset ℕ} (h : Rules 989 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g49451 : 49451 ∈ P := h.two 49451 prime49451 (by decide) (by decide +kernel)
  have g13 : 13 ∈ P := h.edge 13 49451 prime13 (by decide) g49451 (by decide)
  exact (by decide : 41 ≠ 13) (h.unique 7 41 13 prime7 (by decide) g41 g13 (by decide) (by decide))


private theorem rule1013 {P : Finset ℕ} (h : Rules 1013 P) : False := by
  have g2027 : 2027 ∈ P := h.two 2027 prime2027 (by decide) (by decide +kernel)
  exact h.square 13 2027 prime13 (by decide) g2027 (by decide)


private theorem rule1021 {P : Finset ℕ} (h : Rules 1021 P) : False := by
  have g18379 : 18379 ∈ P := h.two 18379 prime18379 (by decide) (by decide +kernel)
  have g919 : 919 ∈ P := h.edge 919 18379 prime919 (by decide) g18379 (by decide)
  exact (by decide : 18379 ≠ 919) (h.unique 5 18379 919 prime5 (by decide) g18379 g919 (by decide) (by decide))


private theorem rule1027 {P : Finset ℕ} (h : Rules 1027 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g16433 : 16433 ∈ P := h.two 16433 prime16433 (by decide) (by decide +kernel)
  have g83 : 83 ∈ P := h.edge 83 16433 prime83 (by decide) g16433 (by decide)
  exact (by decide : 41 ≠ 83) (h.unique 7 41 83 prime7 (by decide) g41 g83 (by decide) (by decide))


private theorem rule1029 {P : Finset ℕ} (h : Rules 1029 P) : False := by
  have g5419 : 5419 ∈ P := h.two 5419 prime5419 (by decide) (by decide +kernel)
  have g8233 : 8233 ∈ P := h.two 8233 prime8233 (by decide) (by decide +kernel)
  have g179 : 179 ∈ P := h.edge 179 8233 prime179 (by decide) g8233 (by decide)
  exact (by decide : 5419 ≠ 179) (h.unique 5 5419 179 prime5 (by decide) g5419 g179 (by decide) (by decide))


private theorem rule1039 {P : Finset ℕ} (h : Rules 1039 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g155851 : 155851 ∈ P := h.two 155851 prime155851 (by decide) (by decide +kernel)
  have g829 : 829 ∈ P := h.edge 829 155851 prime829 (by decide) g155851 (by decide)
  have g83 : 83 ∈ P := h.edge 83 829 prime83 (by decide) g829 (by decide)
  exact (by decide : 41 ≠ 83) (h.unique 7 41 83 prime7 (by decide) g41 g83 (by decide) (by decide))


private theorem rule1049 {P : Finset ℕ} (h : Rules 1049 P) : False := by
  have g2099 : 2099 ∈ P := h.two 2099 prime2099 (by decide) (by decide +kernel)
  exact h.square 5 2099 prime5 (by decide) g2099 (by decide)


private theorem rule1055 {P : Finset ℕ} (h : Rules 1055 P) : False := by
  have g4643 : 4643 ∈ P := h.two 4643 prime4643 (by decide) (by decide +kernel)
  have g43 : 43 ∈ P := h.edge 43 4643 prime43 (by decide) g4643 (by decide)
  exact h.noTwo 11 43 prime11 (by decide) g43 (by decide +kernel) (by decide)


private theorem rule1103 {P : Finset ℕ} (h : Rules 1103 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g227219 : 227219 ∈ P := h.two 227219 prime227219 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 227219) (h.unique 7 41 227219 prime7 (by decide) g41 g227219 (by decide) (by decide))


private theorem rule1133 {P : Finset ℕ} (h : Rules 1133 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g2267 : 2267 ∈ P := h.two 2267 prime2267 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 2267) (h.unique 7 41 2267 prime7 (by decide) g41 g2267 (by decide) (by decide))


private theorem rule1151 {P : Finset ℕ} (h : Rules 1151 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g9209 : 9209 ∈ P := h.two 9209 prime9209 (by decide) (by decide +kernel)
  have g307 : 307 ∈ P := h.edge 307 9209 prime307 (by decide) g9209 (by decide)
  exact (by decide : 41 ≠ 307) (h.unique 7 41 307 prime7 (by decide) g41 g307 (by decide) (by decide))


private theorem rule1157 {P : Finset ℕ} (h : Rules 1157 P) : False := by
  have g179 : 179 ∈ P := h.two 179 prime179 (by decide) (by decide +kernel)
  have g2731 : 2731 ∈ P := h.two 2731 prime2731 (by decide) (by decide +kernel)
  have g683 : 683 ∈ P := h.edge 683 2731 prime683 (by decide) g2731 (by decide)
  have g19 : 19 ∈ P := h.edge 19 683 prime19 (by decide) g683 (by decide)
  exact (by decide : 179 ≠ 19) (h.unique 5 179 19 prime5 (by decide) g179 g19 (by decide) (by decide))


private theorem rule1167 {P : Finset ℕ} (h : Rules 1167 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g9337 : 9337 ∈ P := h.two 9337 prime9337 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 9337) (h.unique 7 41 9337 prime7 (by decide) g41 g9337 (by decide) (by decide))


private theorem rule1169 {P : Finset ℕ} (h : Rules 1169 P) : False := by
  have g37409 : 37409 ∈ P := h.two 37409 prime37409 (by decide) (by decide +kernel)
  exact h.noTwo 43 37409 prime43 (by decide) g37409 (by decide +kernel) (by decide)


private theorem rule1171 {P : Finset ℕ} (h : Rules 1171 P) : False := by
  have g25763 : 25763 ∈ P := h.two 25763 prime25763 (by decide) (by decide +kernel)
  have g113 : 113 ∈ P := h.edge 113 25763 prime113 (by decide) g25763 (by decide)
  exact (by decide : 25763 ≠ 113) (h.unique 19 25763 113 prime19 (by decide) g25763 g113 (by decide) (by decide))


private theorem rule1181 {P : Finset ℕ} (h : Rules 1181 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g59051 : 59051 ∈ P := h.two 59051 prime59051 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 59051) (h.unique 7 41 59051 prime7 (by decide) g41 g59051 (by decide) (by decide))


private theorem rule1229 {P : Finset ℕ} (h : Rules 1229 P) : False := by
  have g2459 : 2459 ∈ P := h.two 2459 prime2459 (by decide) (by decide +kernel)
  exact h.noThree 2459 g2459 (by decide)


private theorem rule1233 {P : Finset ℕ} (h : Rules 1233 P) : False := by
  have g19 : 19 ∈ P := h.two 19 prime19 (by decide) (by decide +kernel)
  have g15619 : 15619 ∈ P := h.two 15619 prime15619 (by decide) (by decide +kernel)
  exact (by decide : 19 ≠ 15619) (h.unique 5 19 15619 prime5 (by decide) g19 g15619 (by decide) (by decide))


private theorem rule1237 {P : Finset ℕ} (h : Rules 1237 P) : False := by
  have g19793 : 19793 ∈ P := h.two 19793 prime19793 (by decide) (by decide +kernel)
  have g3299 : 3299 ∈ P := h.edge 3299 19793 prime3299 (by decide) g19793 (by decide)
  exact h.square 5 3299 prime5 (by decide) g3299 (by decide)


private theorem rule1249 {P : Finset ℕ} (h : Rules 1249 P) : False := by
  have g42467 : 42467 ∈ P := h.two 42467 prime42467 (by decide) (by decide +kernel)
  have g3539 : 3539 ∈ P := h.edge 3539 42467 prime3539 (by decide) g42467 (by decide)
  have g59 : 59 ∈ P := h.edge 59 3539 prime59 (by decide) g3539 (by decide)
  exact (by decide : 3539 ≠ 59) (h.unique 5 3539 59 prime5 (by decide) g3539 g59 (by decide) (by decide))


private theorem rule1253 {P : Finset ℕ} (h : Rules 1253 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g32579 : 32579 ∈ P := h.two 32579 prime32579 (by decide) (by decide +kernel)
  have g181 : 181 ∈ P := h.edge 181 32579 prime181 (by decide) g32579 (by decide)
  exact (by decide : 41 ≠ 181) (h.unique 7 41 181 prime7 (by decide) g41 g181 (by decide) (by decide))


private theorem rule1281 {P : Finset ℕ} (h : Rules 1281 P) : False := by
  have g5419 : 5419 ∈ P := h.two 5419 prime5419 (by decide) (by decide +kernel)
  have g23059 : 23059 ∈ P := h.two 23059 prime23059 (by decide) (by decide +kernel)
  exact (by decide : 5419 ≠ 23059) (h.unique 5 5419 23059 prime5 (by decide) g5419 g23059 (by decide) (by decide))


private theorem rule1283 {P : Finset ℕ} (h : Rules 1283 P) : False := by
  have g7699 : 7699 ∈ P := h.two 7699 prime7699 (by decide) (by decide +kernel)
  exact h.square 5 7699 prime5 (by decide) g7699 (by decide)


private theorem rule1289 {P : Finset ℕ} (h : Rules 1289 P) : False := by
  have g30937 : 30937 ∈ P := h.two 30937 prime30937 (by decide) (by decide +kernel)
  have g499 : 499 ∈ P := h.edge 499 30937 prime499 (by decide) g30937 (by decide)
  exact h.square 5 499 prime5 (by decide) g499 (by decide)


private theorem rule1293 {P : Finset ℕ} (h : Rules 1293 P) : False := by
  have g43963 : 43963 ∈ P := h.two 43963 prime43963 (by decide) (by decide +kernel)
  have g29 : 29 ∈ P := h.edge 29 43963 prime29 (by decide) g43963 (by decide)
  have g379 : 379 ∈ P := h.edge 379 43963 prime379 (by decide) g43963 (by decide)
  exact (by decide : 29 ≠ 379) (h.unique 5 29 379 prime5 (by decide) g29 g379 (by decide) (by decide))


private theorem rule1307 {P : Finset ℕ} (h : Rules 1307 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g10457 : 10457 ∈ P := h.two 10457 prime10457 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 10457) (h.unique 7 41 10457 prime7 (by decide) g41 g10457 (by decide) (by decide))


private theorem rule1313 {P : Finset ℕ} (h : Rules 1313 P) : False := by
  have g244219 : 244219 ∈ P := h.two 244219 prime244219 (by decide) (by decide +kernel)
  have g2731 : 2731 ∈ P := h.two 2731 prime2731 (by decide) (by decide +kernel)
  have g683 : 683 ∈ P := h.edge 683 2731 prime683 (by decide) g2731 (by decide)
  have g19 : 19 ∈ P := h.edge 19 683 prime19 (by decide) g683 (by decide)
  exact (by decide : 244219 ≠ 19) (h.unique 5 244219 19 prime5 (by decide) g244219 g19 (by decide) (by decide))


private theorem rule1317 {P : Finset ℕ} (h : Rules 1317 P) : False := by
  have g13171 : 13171 ∈ P := h.two 13171 prime13171 (by decide) (by decide +kernel)
  have g89 : 89 ∈ P := h.edge 89 13171 prime89 (by decide) g13171 (by decide)
  have g37 : 37 ∈ P := h.edge 37 13171 prime37 (by decide) g13171 (by decide)
  have g19 : 19 ∈ P := h.edge 19 37 prime19 (by decide) g37 (by decide)
  exact (by decide : 89 ≠ 19) (h.unique 5 89 19 prime5 (by decide) g89 g19 (by decide) (by decide))


private theorem rule1327 {P : Finset ℕ} (h : Rules 1327 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g7963 : 7963 ∈ P := h.two 7963 prime7963 (by decide) (by decide +kernel)
  have g181 : 181 ∈ P := h.edge 181 7963 prime181 (by decide) g7963 (by decide)
  exact (by decide : 41 ≠ 181) (h.unique 7 41 181 prime7 (by decide) g41 g181 (by decide) (by decide))


private theorem rule1329 {P : Finset ℕ} (h : Rules 1329 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g2659 : 2659 ∈ P := h.two 2659 prime2659 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 2659) (h.unique 7 41 2659 prime7 (by decide) g41 g2659 (by decide) (by decide))


private theorem rule1355 {P : Finset ℕ} (h : Rules 1355 P) : False := by
  have g1627 : 1627 ∈ P := h.two 1627 prime1627 (by decide) (by decide +kernel)
  exact h.noTwo 11 1627 prime11 (by decide) g1627 (by decide +kernel) (by decide)


private theorem rule1359 {P : Finset ℕ} (h : Rules 1359 P) : False := by
  have g907 : 907 ∈ P := h.two 907 prime907 (by decide) (by decide +kernel)
  have g227 : 227 ∈ P := h.edge 227 907 prime227 (by decide) g907 (by decide)
  exact h.noTwo 19 227 prime19 (by decide) g227 (by decide +kernel) (by decide)


private theorem rule1361 {P : Finset ℕ} (h : Rules 1361 P) : False := by
  have g10889 : 10889 ∈ P := h.two 10889 prime10889 (by decide) (by decide +kernel)
  exact h.square 11 10889 prime11 (by decide) g10889 (by decide)


private theorem rule1393 {P : Finset ℕ} (h : Rules 1393 P) : False := by
  have g256313 : 256313 ∈ P := h.two 256313 prime256313 (by decide) (by decide +kernel)
  have g42719 : 42719 ∈ P := h.edge 42719 256313 prime42719 (by decide) g256313 (by decide)
  have g89 : 89 ∈ P := h.edge 89 42719 prime89 (by decide) g42719 (by decide)
  exact (by decide : 42719 ≠ 89) (h.unique 5 42719 89 prime5 (by decide) g42719 g89 (by decide) (by decide))


private theorem rule1399 {P : Finset ℕ} (h : Rules 1399 P) : False := by
  have g33577 : 33577 ∈ P := h.two 33577 prime33577 (by decide) (by decide +kernel)
  have g163 : 163 ∈ P := h.edge 163 33577 prime163 (by decide) g33577 (by decide)
  exact h.noThree 163 g163 (by decide)


private theorem rule1401 {P : Finset ℕ} (h : Rules 1401 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g2803 : 2803 ∈ P := h.two 2803 prime2803 (by decide) (by decide +kernel)
  have g701 : 701 ∈ P := h.edge 701 2803 prime701 (by decide) g2803 (by decide)
  have g13 : 13 ∈ P := h.edge 13 701 prime13 (by decide) g701 (by decide)
  exact (by decide : 41 ≠ 13) (h.unique 7 41 13 prime7 (by decide) g41 g13 (by decide) (by decide))


private theorem rule1421 {P : Finset ℕ} (h : Rules 1421 P) : False := by
  have g59 : 59 ∈ P := h.two 59 prime59 (by decide) (by decide +kernel)
  have g2843 : 2843 ∈ P := h.two 2843 prime2843 (by decide) (by decide +kernel)
  have g79 : 79 ∈ P := h.edge 79 2843 prime79 (by decide) g2843 (by decide)
  exact (by decide : 59 ≠ 79) (h.unique 5 59 79 prime5 (by decide) g59 g79 (by decide) (by decide))


private theorem rule1451 {P : Finset ℕ} (h : Rules 1451 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g8707 : 8707 ∈ P := h.two 8707 prime8707 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 8707) (h.unique 7 41 8707 prime7 (by decide) g41 g8707 (by decide) (by decide))


private theorem rule1467 {P : Finset ℕ} (h : Rules 1467 P) : False := by
  have g19 : 19 ∈ P := h.two 19 prime19 (by decide) (by decide +kernel)
  have g196579 : 196579 ∈ P := h.two 196579 prime196579 (by decide) (by decide +kernel)
  exact (by decide : 19 ≠ 196579) (h.unique 5 19 196579 prime5 (by decide) g19 g196579 (by decide) (by decide))


private theorem rule1477 {P : Finset ℕ} (h : Rules 1477 P) : False := by
  have g85667 : 85667 ∈ P := h.two 85667 prime85667 (by decide) (by decide +kernel)
  exact h.square 11 85667 prime11 (by decide) g85667 (by decide)


private theorem rule1481 {P : Finset ℕ} (h : Rules 1481 P) : False := by
  have g145139 : 145139 ∈ P := h.two 145139 prime145139 (by decide) (by decide +kernel)
  exact h.noThree 145139 g145139 (by decide)


private theorem rule1499 {P : Finset ℕ} (h : Rules 1499 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g44971 : 44971 ∈ P := h.two 44971 prime44971 (by decide) (by decide +kernel)
  have g11243 : 11243 ∈ P := h.edge 11243 44971 prime11243 (by decide) g44971 (by decide)
  have g937 : 937 ∈ P := h.edge 937 11243 prime937 (by decide) g11243 (by decide)
  exact (by decide : 41 ≠ 937) (h.unique 7 41 937 prime7 (by decide) g41 g937 (by decide) (by decide))


private theorem rule1507 {P : Finset ℕ} (h : Rules 1507 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g9043 : 9043 ∈ P := h.two 9043 prime9043 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 9043) (h.unique 7 41 9043 prime7 (by decide) g41 g9043 (by decide) (by decide))


private theorem rule1509 {P : Finset ℕ} (h : Rules 1509 P) : False := by
  have g3019 : 3019 ∈ P := h.two 3019 prime3019 (by decide) (by decide +kernel)
  have g151 : 151 ∈ P := h.edge 151 3019 prime151 (by decide) g3019 (by decide)
  have g19 : 19 ∈ P := h.edge 19 151 prime19 (by decide) g151 (by decide)
  exact (by decide : 3019 ≠ 19) (h.unique 5 3019 19 prime5 (by decide) g3019 g19 (by decide) (by decide))


private theorem rule1511 {P : Finset ℕ} (h : Rules 1511 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g9067 : 9067 ∈ P := h.two 9067 prime9067 (by decide) (by decide +kernel)
  have g2267 : 2267 ∈ P := h.edge 2267 9067 prime2267 (by decide) g9067 (by decide)
  exact (by decide : 41 ≠ 2267) (h.unique 7 41 2267 prime7 (by decide) g41 g2267 (by decide) (by decide))


private theorem rule1523 {P : Finset ℕ} (h : Rules 1523 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g21323 : 21323 ∈ P := h.two 21323 prime21323 (by decide) (by decide +kernel)
  have g1777 : 1777 ∈ P := h.edge 1777 21323 prime1777 (by decide) g21323 (by decide)
  exact (by decide : 41 ≠ 1777) (h.unique 7 41 1777 prime7 (by decide) g41 g1777 (by decide) (by decide))


private theorem rule1541 {P : Finset ℕ} (h : Rules 1541 P) : False := by
  have g12329 : 12329 ∈ P := h.two 12329 prime12329 (by decide) (by decide +kernel)
  have g27739 : 27739 ∈ P := h.two 27739 prime27739 (by decide) (by decide +kernel)
  exact (by decide : 12329 ≠ 27739) (h.unique 5 12329 27739 prime5 (by decide) g12329 g27739 (by decide) (by decide))


private theorem rule1557 {P : Finset ℕ} (h : Rules 1557 P) : False := by
  have g19 : 19 ∈ P := h.two 19 prime19 (by decide) (by decide +kernel)
  have g347 : 347 ∈ P := h.two 347 prime347 (by decide) (by decide +kernel)
  have g29 : 29 ∈ P := h.edge 29 347 prime29 (by decide) g347 (by decide)
  exact (by decide : 19 ≠ 29) (h.unique 5 19 29 prime5 (by decide) g19 g29 (by decide) (by decide))


private theorem rule1559 {P : Finset ℕ} (h : Rules 1559 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g12473 : 12473 ∈ P := h.two 12473 prime12473 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 12473) (h.unique 7 41 12473 prime7 (by decide) g41 g12473 (by decide) (by decide))


private theorem rule1567 {P : Finset ℕ} (h : Rules 1567 P) : False := by
  have g9403 : 9403 ∈ P := h.two 9403 prime9403 (by decide) (by decide +kernel)
  have g2351 : 2351 ∈ P := h.edge 2351 9403 prime2351 (by decide) g9403 (by decide)
  exact h.square 7 2351 prime7 (by decide) g2351 (by decide)


private theorem rule1571 {P : Finset ℕ} (h : Rules 1571 P) : False := by
  have g12569 : 12569 ∈ P := h.two 12569 prime12569 (by decide) (by decide +kernel)
  have g419 : 419 ∈ P := h.edge 419 12569 prime419 (by decide) g12569 (by decide)
  exact (by decide : 12569 ≠ 419) (h.unique 5 12569 419 prime5 (by decide) g12569 g419 (by decide) (by decide))


private theorem rule1579 {P : Finset ℕ} (h : Rules 1579 P) : False := by
  have g34739 : 34739 ∈ P := h.two 34739 prime34739 (by decide) (by decide +kernel)
  have g193 : 193 ∈ P := h.edge 193 34739 prime193 (by decide) g34739 (by decide)
  have g97 : 97 ∈ P := h.edge 97 193 prime97 (by decide) g193 (by decide)
  exact h.square 7 97 prime7 (by decide) g97 (by decide)


private theorem rule1603 {P : Finset ℕ} (h : Rules 1603 P) : False := by
  have g43 : 43 ∈ P := h.two 43 prime43 (by decide) (by decide +kernel)
  have g48091 : 48091 ∈ P := h.two 48091 prime48091 (by decide) (by decide +kernel)
  exact (by decide : 43 ≠ 48091) (h.unique 11 43 48091 prime11 (by decide) g43 g48091 (by decide) (by decide))


private theorem rule1609 {P : Finset ℕ} (h : Rules 1609 P) : False := by
  have g16091 : 16091 ∈ P := h.two 16091 prime16091 (by decide) (by decide +kernel)
  have g149 : 149 ∈ P := h.edge 149 16091 prime149 (by decide) g16091 (by decide)
  exact h.square 5 149 prime5 (by decide) g149 (by decide)


private theorem rule1613 {P : Finset ℕ} (h : Rules 1613 P) : False := by
  have g38713 : 38713 ∈ P := h.two 38713 prime38713 (by decide) (by decide +kernel)
  have g1489 : 1489 ∈ P := h.edge 1489 38713 prime1489 (by decide) g38713 (by decide)
  have g149 : 149 ∈ P := h.edge 149 1489 prime149 (by decide) g1489 (by decide)
  exact h.square 5 149 prime5 (by decide) g149 (by decide)


private theorem rule1621 {P : Finset ℕ} (h : Rules 1621 P) : False := by
  have g29179 : 29179 ∈ P := h.two 29179 prime29179 (by decide) (by decide +kernel)
  have g1459 : 1459 ∈ P := h.edge 1459 29179 prime1459 (by decide) g29179 (by decide)
  exact (by decide : 29179 ≠ 1459) (h.unique 5 29179 1459 prime5 (by decide) g29179 g1459 (by decide) (by decide))


private theorem rule1661 {P : Finset ℕ} (h : Rules 1661 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g3323 : 3323 ∈ P := h.two 3323 prime3323 (by decide) (by decide +kernel)
  have g277 : 277 ∈ P := h.edge 277 3323 prime277 (by decide) g3323 (by decide)
  have g139 : 139 ∈ P := h.edge 139 277 prime139 (by decide) g277 (by decide)
  exact (by decide : 41 ≠ 139) (h.unique 7 41 139 prime7 (by decide) g41 g139 (by decide) (by decide))


private theorem rule1669 {P : Finset ℕ} (h : Rules 1669 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g16691 : 16691 ∈ P := h.two 16691 prime16691 (by decide) (by decide +kernel)
  have g13 : 13 ∈ P := h.edge 13 16691 prime13 (by decide) g16691 (by decide)
  exact (by decide : 41 ≠ 13) (h.unique 7 41 13 prime7 (by decide) g41 g13 (by decide) (by decide))


private theorem rule1673 {P : Finset ℕ} (h : Rules 1673 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g123803 : 123803 ∈ P := h.two 123803 prime123803 (by decide) (by decide +kernel)
  have g181 : 181 ∈ P := h.edge 181 123803 prime181 (by decide) g123803 (by decide)
  exact (by decide : 41 ≠ 181) (h.unique 7 41 181 prime7 (by decide) g41 g181 (by decide) (by decide))


private theorem rule1679 {P : Finset ℕ} (h : Rules 1679 P) : False := by
  have g174617 : 174617 ∈ P := h.two 174617 prime174617 (by decide) (by decide +kernel)
  have g89 : 89 ∈ P := h.edge 89 174617 prime89 (by decide) g174617 (by decide)
  have g109 : 109 ∈ P := h.edge 109 174617 prime109 (by decide) g174617 (by decide)
  exact (by decide : 89 ≠ 109) (h.unique 5 89 109 prime5 (by decide) g89 g109 (by decide) (by decide))


private theorem rule1687 {P : Finset ℕ} (h : Rules 1687 P) : False := by
  have g43 : 43 ∈ P := h.two 43 prime43 (by decide) (by decide +kernel)
  have g26993 : 26993 ∈ P := h.two 26993 prime26993 (by decide) (by decide +kernel)
  exact (by decide : 43 ≠ 26993) (h.unique 11 43 26993 prime11 (by decide) g43 g26993 (by decide) (by decide))


private theorem rule1713 {P : Finset ℕ} (h : Rules 1713 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g274081 : 274081 ∈ P := h.two 274081 prime274081 (by decide) (by decide +kernel)
  have g3187 : 3187 ∈ P := h.edge 3187 274081 prime3187 (by decide) g274081 (by decide)
  have g797 : 797 ∈ P := h.edge 797 3187 prime797 (by decide) g3187 (by decide)
  exact (by decide : 41 ≠ 797) (h.unique 7 41 797 prime7 (by decide) g41 g797 (by decide) (by decide))


private theorem rule1733 {P : Finset ℕ} (h : Rules 1733 P) : False := by
  have g3467 : 3467 ∈ P := h.two 3467 prime3467 (by decide) (by decide +kernel)
  exact h.square 17 3467 prime17 (by decide) g3467 (by decide)


private theorem rule1735 {P : Finset ℕ} (h : Rules 1735 P) : False := by
  have g166561 : 166561 ∈ P := h.two 166561 prime166561 (by decide) (by decide +kernel)
  exact h.noTwo 11 166561 prime11 (by decide) g166561 (by decide +kernel) (by decide)


private theorem rule1745 {P : Finset ℕ} (h : Rules 1745 P) : False := by
  have g3491 : 3491 ∈ P := h.two 3491 prime3491 (by decide) (by decide +kernel)
  have g97 : 97 ∈ P := h.edge 97 3491 prime97 (by decide) g3491 (by decide)
  exact h.square 7 97 prime7 (by decide) g97 (by decide)


private theorem rule1765 {P : Finset ℕ} (h : Rules 1765 P) : False := by
  have g31771 : 31771 ∈ P := h.two 31771 prime31771 (by decide) (by decide +kernel)
  exact h.square 13 31771 prime13 (by decide) g31771 (by decide)


private theorem rule1769 {P : Finset ℕ} (h : Rules 1769 P) : False := by
  have g3539 : 3539 ∈ P := h.two 3539 prime3539 (by decide) (by decide +kernel)
  exact h.noTwo 59 3539 prime59 (by decide) g3539 (by decide +kernel) (by decide)


private theorem rule1773 {P : Finset ℕ} (h : Rules 1773 P) : False := by
  have g3547 : 3547 ∈ P := h.two 3547 prime3547 (by decide) (by decide +kernel)
  have g887 : 887 ∈ P := h.edge 887 3547 prime887 (by decide) g3547 (by decide)
  have g37 : 37 ∈ P := h.edge 37 887 prime37 (by decide) g887 (by decide)
  exact h.noTwo 19 37 prime19 (by decide) g37 (by decide +kernel) (by decide)


private theorem rule1779 {P : Finset ℕ} (h : Rules 1779 P) : False := by
  have g39139 : 39139 ∈ P := h.two 39139 prime39139 (by decide) (by decide +kernel)
  have g19 : 19 ∈ P := h.edge 19 39139 prime19 (by decide) g39139 (by decide)
  exact (by decide : 39139 ≠ 19) (h.unique 5 39139 19 prime5 (by decide) g39139 g19 (by decide) (by decide))


private theorem rule1781 {P : Finset ℕ} (h : Rules 1781 P) : False := by
  have g14249 : 14249 ∈ P := h.two 14249 prime14249 (by decide) (by decide +kernel)
  exact h.square 5 14249 prime5 (by decide) g14249 (by decide)


private theorem rule1789 {P : Finset ℕ} (h : Rules 1789 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g42937 : 42937 ∈ P := h.two 42937 prime42937 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 42937) (h.unique 7 41 42937 prime7 (by decide) g41 g42937 (by decide) (by decide))


private theorem rule1793 {P : Finset ℕ} (h : Rules 1793 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g46619 : 46619 ∈ P := h.two 46619 prime46619 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 46619) (h.unique 7 41 46619 prime7 (by decide) g41 g46619 (by decide) (by decide))


private theorem rule1795 {P : Finset ℕ} (h : Rules 1795 P) : False := by
  have g10771 : 10771 ∈ P := h.two 10771 prime10771 (by decide) (by decide +kernel)
  have g2693 : 2693 ∈ P := h.edge 2693 10771 prime2693 (by decide) g10771 (by decide)
  have g449 : 449 ∈ P := h.edge 449 2693 prime449 (by decide) g2693 (by decide)
  exact h.square 5 449 prime5 (by decide) g449 (by decide)


private theorem rule1797 {P : Finset ℕ} (h : Rules 1797 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g17971 : 17971 ∈ P := h.two 17971 prime17971 (by decide) (by decide +kernel)
  have g4493 : 4493 ∈ P := h.edge 4493 17971 prime4493 (by decide) g17971 (by decide)
  exact (by decide : 41 ≠ 4493) (h.unique 7 41 4493 prime7 (by decide) g41 g4493 (by decide) (by decide))


private theorem rule1823 {P : Finset ℕ} (h : Rules 1823 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g43753 : 43753 ∈ P := h.two 43753 prime43753 (by decide) (by decide +kernel)
  have g167 : 167 ∈ P := h.edge 167 43753 prime167 (by decide) g43753 (by decide)
  exact (by decide : 41 ≠ 167) (h.unique 7 41 167 prime7 (by decide) g41 g167 (by decide) (by decide))


private theorem rule1837 {P : Finset ℕ} (h : Rules 1837 P) : False := by
  have g62459 : 62459 ∈ P := h.two 62459 prime62459 (by decide) (by decide +kernel)
  have g683 : 683 ∈ P := h.two 683 prime683 (by decide) (by decide +kernel)
  have g19 : 19 ∈ P := h.edge 19 683 prime19 (by decide) g683 (by decide)
  exact (by decide : 62459 ≠ 19) (h.unique 5 62459 19 prime5 (by decide) g62459 g19 (by decide) (by decide))


private theorem rule1839 {P : Finset ℕ} (h : Rules 1839 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g14713 : 14713 ∈ P := h.two 14713 prime14713 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 14713) (h.unique 7 41 14713 prime7 (by decide) g41 g14713 (by decide) (by decide))


private theorem rule1889 {P : Finset ℕ} (h : Rules 1889 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g3779 : 3779 ∈ P := h.two 3779 prime3779 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 3779) (h.unique 7 41 3779 prime7 (by decide) g41 g3779 (by decide) (by decide))


private theorem rule1895 {P : Finset ℕ} (h : Rules 1895 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g45481 : 45481 ∈ P := h.two 45481 prime45481 (by decide) (by decide +kernel)
  have g22741 : 22741 ∈ P := h.edge 22741 45481 prime22741 (by decide) g45481 (by decide)
  have g83 : 83 ∈ P := h.edge 83 22741 prime83 (by decide) g22741 (by decide)
  exact (by decide : 41 ≠ 83) (h.unique 7 41 83 prime7 (by decide) g41 g83 (by decide) (by decide))


private theorem rule1897 {P : Finset ℕ} (h : Rules 1897 P) : False := by
  have g43 : 43 ∈ P := h.two 43 prime43 (by decide) (by decide +kernel)
  have g1627 : 1627 ∈ P := h.two 1627 prime1627 (by decide) (by decide +kernel)
  exact (by decide : 43 ≠ 1627) (h.unique 11 43 1627 prime11 (by decide) g43 g1627 (by decide) (by decide))


private theorem rule1903 {P : Finset ℕ} (h : Rules 1903 P) : False := by
  have g347 : 347 ∈ P := h.two 347 prime347 (by decide) (by decide +kernel)
  have g29 : 29 ∈ P := h.edge 29 347 prime29 (by decide) g347 (by decide)
  have g683 : 683 ∈ P := h.two 683 prime683 (by decide) (by decide +kernel)
  have g19 : 19 ∈ P := h.edge 19 683 prime19 (by decide) g683 (by decide)
  exact (by decide : 29 ≠ 19) (h.unique 5 29 19 prime5 (by decide) g29 g19 (by decide) (by decide))


private theorem rule1915 {P : Finset ℕ} (h : Rules 1915 P) : False := by
  have g11491 : 11491 ∈ P := h.two 11491 prime11491 (by decide) (by decide +kernel)
  exact h.square 13 11491 prime13 (by decide) g11491 (by decide)


private theorem rule1933 {P : Finset ℕ} (h : Rules 1933 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g278353 : 278353 ∈ P := h.two 278353 prime278353 (by decide) (by decide +kernel)
  have g139177 : 139177 ∈ P := h.edge 139177 278353 prime139177 (by decide) g278353 (by decide)
  have g13 : 13 ∈ P := h.edge 13 139177 prime13 (by decide) g139177 (by decide)
  exact (by decide : 41 ≠ 13) (h.unique 7 41 13 prime7 (by decide) g41 g13 (by decide) (by decide))


private theorem rule1967 {P : Finset ℕ} (h : Rules 1967 P) : False := by
  have g563 : 563 ∈ P := h.two 563 prime563 (by decide) (by decide +kernel)
  have g106219 : 106219 ∈ P := h.two 106219 prime106219 (by decide) (by decide +kernel)
  exact (by decide : 563 ≠ 106219) (h.unique 47 563 106219 prime47 (by decide) g563 g106219 (by decide) (by decide))


private theorem rule1973 {P : Finset ℕ} (h : Rules 1973 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g3947 : 3947 ∈ P := h.two 3947 prime3947 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 3947) (h.unique 7 41 3947 prime7 (by decide) g41 g3947 (by decide) (by decide))


private theorem rule1991 {P : Finset ℕ} (h : Rules 1991 P) : False := by
  have g683 : 683 ∈ P := h.two 683 prime683 (by decide) (by decide +kernel)
  have g1811 : 1811 ∈ P := h.two 1811 prime1811 (by decide) (by decide +kernel)
  have g151 : 151 ∈ P := h.edge 151 1811 prime151 (by decide) g1811 (by decide)
  exact (by decide : 683 ≠ 151) (h.unique 19 683 151 prime19 (by decide) g683 g151 (by decide) (by decide))


private theorem rule2027 {P : Finset ℕ} (h : Rules 2027 P) : False := by
  have g12163 : 12163 ∈ P := h.two 12163 prime12163 (by decide) (by decide +kernel)
  have g3041 : 3041 ∈ P := h.edge 3041 12163 prime3041 (by decide) g12163 (by decide)
  exact h.square 13 3041 prime13 (by decide) g3041 (by decide)


private theorem rule2031 {P : Finset ℕ} (h : Rules 2031 P) : False := by
  have g32497 : 32497 ∈ P := h.two 32497 prime32497 (by decide) (by decide +kernel)
  have g16249 : 16249 ∈ P := h.edge 16249 32497 prime16249 (by decide) g32497 (by decide)
  exact h.square 5 16249 prime5 (by decide) g16249 (by decide)


private theorem rule2045 {P : Finset ℕ} (h : Rules 2045 P) : False := by
  have g4091 : 4091 ∈ P := h.two 4091 prime4091 (by decide) (by decide +kernel)
  exact h.noTwo 11 4091 prime11 (by decide) g4091 (by decide +kernel) (by decide)


private theorem rule2049 {P : Finset ℕ} (h : Rules 2049 P) : False := by
  have g4099 : 4099 ∈ P := h.two 4099 prime4099 (by decide) (by decide +kernel)
  exact h.square 5 4099 prime5 (by decide) g4099 (by decide)


private theorem rule2069 {P : Finset ℕ} (h : Rules 2069 P) : False := by
  have g4139 : 4139 ∈ P := h.two 4139 prime4139 (by decide) (by decide +kernel)
  have g16553 : 16553 ∈ P := h.two 16553 prime16553 (by decide) (by decide +kernel)
  have g89 : 89 ∈ P := h.edge 89 16553 prime89 (by decide) g16553 (by decide)
  exact (by decide : 4139 ≠ 89) (h.unique 5 4139 89 prime5 (by decide) g4139 g89 (by decide) (by decide))


private theorem rule2077 {P : Finset ℕ} (h : Rules 2077 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g132929 : 132929 ∈ P := h.two 132929 prime132929 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 132929) (h.unique 7 41 132929 prime7 (by decide) g41 g132929 (by decide) (by decide))


private theorem rule2081 {P : Finset ℕ} (h : Rules 2081 P) : False := by
  have g16649 : 16649 ∈ P := h.two 16649 prime16649 (by decide) (by decide +kernel)
  exact h.square 5 16649 prime5 (by decide) g16649 (by decide)


private theorem rule2101 {P : Finset ℕ} (h : Rules 2101 P) : False := by
  have g172283 : 172283 ∈ P := h.two 172283 prime172283 (by decide) (by decide +kernel)
  exact h.square 7 172283 prime7 (by decide) g172283 (by decide)


private theorem rule2103 {P : Finset ℕ} (h : Rules 2103 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g214507 : 214507 ∈ P := h.two 214507 prime214507 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 214507) (h.unique 7 41 214507 prime7 (by decide) g41 g214507 (by decide) (by decide))


private theorem rule2117 {P : Finset ℕ} (h : Rules 2117 P) : False := by
  have g59 : 59 ∈ P := h.two 59 prime59 (by decide) (by decide +kernel)
  have g1753 : 1753 ∈ P := h.two 1753 prime1753 (by decide) (by decide +kernel)
  have g877 : 877 ∈ P := h.edge 877 1753 prime877 (by decide) g1753 (by decide)
  have g439 : 439 ∈ P := h.edge 439 877 prime439 (by decide) g877 (by decide)
  exact (by decide : 59 ≠ 439) (h.unique 5 59 439 prime5 (by decide) g59 g439 (by decide) (by decide))


private theorem rule2121 {P : Finset ℕ} (h : Rules 2121 P) : False := by
  have g5419 : 5419 ∈ P := h.two 5419 prime5419 (by decide) (by decide +kernel)
  have g4243 : 4243 ∈ P := h.two 4243 prime4243 (by decide) (by decide +kernel)
  have g1061 : 1061 ∈ P := h.edge 1061 4243 prime1061 (by decide) g4243 (by decide)
  have g59 : 59 ∈ P := h.edge 59 1061 prime59 (by decide) g1061 (by decide)
  exact (by decide : 5419 ≠ 59) (h.unique 5 5419 59 prime5 (by decide) g5419 g59 (by decide) (by decide))


private theorem rule2129 {P : Finset ℕ} (h : Rules 2129 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g17033 : 17033 ∈ P := h.two 17033 prime17033 (by decide) (by decide +kernel)
  have g167 : 167 ∈ P := h.edge 167 17033 prime167 (by decide) g17033 (by decide)
  exact (by decide : 41 ≠ 167) (h.unique 7 41 167 prime7 (by decide) g41 g167 (by decide) (by decide))


private theorem rule2141 {P : Finset ℕ} (h : Rules 2141 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g4283 : 4283 ∈ P := h.two 4283 prime4283 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 4283) (h.unique 7 41 4283 prime7 (by decide) g41 g4283 (by decide) (by decide))


private theorem rule2155 {P : Finset ℕ} (h : Rules 2155 P) : False := by
  have g86201 : 86201 ∈ P := h.two 86201 prime86201 (by decide) (by decide +kernel)
  have g4789 : 4789 ∈ P := h.edge 4789 86201 prime4789 (by decide) g86201 (by decide)
  have g479 : 479 ∈ P := h.edge 479 4789 prime479 (by decide) g4789 (by decide)
  exact (by decide : 4789 ≠ 479) (h.unique 5 4789 479 prime5 (by decide) g4789 g479 (by decide) (by decide))


private theorem rule2165 {P : Finset ℕ} (h : Rules 2165 P) : False := by
  have g17321 : 17321 ∈ P := h.two 17321 prime17321 (by decide) (by decide +kernel)
  have g2887 : 2887 ∈ P := h.edge 2887 17321 prime2887 (by decide) g17321 (by decide)
  exact h.square 19 2887 prime19 (by decide) g2887 (by decide)


private theorem rule2171 {P : Finset ℕ} (h : Rules 2171 P) : False := by
  have g82499 : 82499 ∈ P := h.two 82499 prime82499 (by decide) (by decide +kernel)
  exact h.square 5 82499 prime5 (by decide) g82499 (by decide)


private theorem rule2177 {P : Finset ℕ} (h : Rules 2177 P) : False := by
  have g17417 : 17417 ∈ P := h.two 17417 prime17417 (by decide) (by decide +kernel)
  have g2903 : 2903 ∈ P := h.edge 2903 17417 prime2903 (by decide) g17417 (by decide)
  exact h.square 11 2903 prime11 (by decide) g2903 (by decide)


private theorem rule2191 {P : Finset ℕ} (h : Rules 2191 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g153371 : 153371 ∈ P := h.two 153371 prime153371 (by decide) (by decide +kernel)
  have g12781 : 12781 ∈ P := h.edge 12781 153371 prime12781 (by decide) g153371 (by decide)
  exact (by decide : 41 ≠ 12781) (h.unique 7 41 12781 prime7 (by decide) g41 g12781 (by decide) (by decide))


private theorem rule2195 {P : Finset ℕ} (h : Rules 2195 P) : False := by
  have g228281 : 228281 ∈ P := h.two 228281 prime228281 (by decide) (by decide +kernel)
  have g38047 : 38047 ∈ P := h.edge 38047 228281 prime38047 (by decide) g228281 (by decide)
  exact h.noThree 38047 g38047 (by decide)


private theorem rule2197 {P : Finset ℕ} (h : Rules 2197 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g35153 : 35153 ∈ P := h.two 35153 prime35153 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 35153) (h.unique 7 41 35153 prime7 (by decide) g41 g35153 (by decide) (by decide))


private theorem rule2201 {P : Finset ℕ} (h : Rules 2201 P) : False := by
  have g105649 : 105649 ∈ P := h.two 105649 prime105649 (by decide) (by decide +kernel)
  exact h.square 5 105649 prime5 (by decide) g105649 (by decide)


private theorem rule2203 {P : Finset ℕ} (h : Rules 2203 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g13219 : 13219 ∈ P := h.two 13219 prime13219 (by decide) (by decide +kernel)
  have g661 : 661 ∈ P := h.edge 661 13219 prime661 (by decide) g13219 (by decide)
  have g331 : 331 ∈ P := h.edge 331 661 prime331 (by decide) g661 (by decide)
  have g83 : 83 ∈ P := h.edge 83 331 prime83 (by decide) g331 (by decide)
  exact (by decide : 41 ≠ 83) (h.unique 7 41 83 prime7 (by decide) g41 g83 (by decide) (by decide))


private theorem rule2215 {P : Finset ℕ} (h : Rules 2215 P) : False := by
  have g48731 : 48731 ∈ P := h.two 48731 prime48731 (by decide) (by decide +kernel)
  have g131 : 131 ∈ P := h.edge 131 48731 prime131 (by decide) g48731 (by decide)
  exact h.noTwo 11 131 prime11 (by decide) g131 (by decide +kernel) (by decide)


private theorem rule2217 {P : Finset ℕ} (h : Rules 2217 P) : False := by
  have g124153 : 124153 ∈ P := h.two 124153 prime124153 (by decide) (by decide +kernel)
  have g2699 : 2699 ∈ P := h.edge 2699 124153 prime2699 (by decide) g124153 (by decide)
  exact h.square 5 2699 prime5 (by decide) g2699 (by decide)


private theorem rule2221 {P : Finset ℕ} (h : Rules 2221 P) : False := by
  have g39979 : 39979 ∈ P := h.two 39979 prime39979 (by decide) (by decide +kernel)
  have g1999 : 1999 ∈ P := h.edge 1999 39979 prime1999 (by decide) g39979 (by decide)
  exact h.square 5 1999 prime5 (by decide) g1999 (by decide)


private theorem rule2239 {P : Finset ℕ} (h : Rules 2239 P) : False := by
  have g107473 : 107473 ∈ P := h.two 107473 prime107473 (by decide) (by decide +kernel)
  have g29 : 29 ∈ P := h.edge 29 107473 prime29 (by decide) g107473 (by decide)
  have g109 : 109 ∈ P := h.edge 109 107473 prime109 (by decide) g107473 (by decide)
  exact (by decide : 29 ≠ 109) (h.unique 5 29 109 prime5 (by decide) g29 g109 (by decide) (by decide))


private theorem rule2249 {P : Finset ℕ} (h : Rules 2249 P) : False := by
  have g347 : 347 ∈ P := h.two 347 prime347 (by decide) (by decide +kernel)
  have g29 : 29 ∈ P := h.edge 29 347 prime29 (by decide) g347 (by decide)
  have g2731 : 2731 ∈ P := h.two 2731 prime2731 (by decide) (by decide +kernel)
  have g683 : 683 ∈ P := h.edge 683 2731 prime683 (by decide) g2731 (by decide)
  have g19 : 19 ∈ P := h.edge 19 683 prime19 (by decide) g683 (by decide)
  exact (by decide : 29 ≠ 19) (h.unique 5 29 19 prime5 (by decide) g29 g19 (by decide) (by decide))


private theorem rule2259 {P : Finset ℕ} (h : Rules 2259 P) : False := by
  have g19 : 19 ∈ P := h.two 19 prime19 (by decide) (by decide +kernel)
  have g31627 : 31627 ∈ P := h.two 31627 prime31627 (by decide) (by decide +kernel)
  have g7907 : 7907 ∈ P := h.edge 7907 31627 prime7907 (by decide) g31627 (by decide)
  have g659 : 659 ∈ P := h.edge 659 7907 prime659 (by decide) g7907 (by decide)
  exact (by decide : 19 ≠ 659) (h.unique 5 19 659 prime5 (by decide) g19 g659 (by decide) (by decide))


private theorem rule2271 {P : Finset ℕ} (h : Rules 2271 P) : False := by
  have g18169 : 18169 ∈ P := h.two 18169 prime18169 (by decide) (by decide +kernel)
  have g79 : 79 ∈ P := h.edge 79 18169 prime79 (by decide) g18169 (by decide)
  exact (by decide : 18169 ≠ 79) (h.unique 5 18169 79 prime5 (by decide) g18169 g79 (by decide) (by decide))


private theorem rule2273 {P : Finset ℕ} (h : Rules 2273 P) : False := by
  have g4547 : 4547 ∈ P := h.two 4547 prime4547 (by decide) (by decide +kernel)
  have g379 : 379 ∈ P := h.edge 379 4547 prime379 (by decide) g4547 (by decide)
  have g19 : 19 ∈ P := h.edge 19 379 prime19 (by decide) g379 (by decide)
  exact (by decide : 379 ≠ 19) (h.unique 5 379 19 prime5 (by decide) g379 g19 (by decide) (by decide))


private theorem rule2279 {P : Finset ℕ} (h : Rules 2279 P) : False := by
  have g18233 : 18233 ∈ P := h.two 18233 prime18233 (by decide) (by decide +kernel)
  have g1013 : 1013 ∈ P := h.edge 1013 18233 prime1013 (by decide) g18233 (by decide)
  exact h.square 13 1013 prime13 (by decide) g1013 (by decide)


private theorem rule2285 {P : Finset ℕ} (h : Rules 2285 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g41131 : 41131 ∈ P := h.two 41131 prime41131 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 41131) (h.unique 7 41 41131 prime7 (by decide) g41 g41131 (by decide) (by decide))


private theorem rule2335 {P : Finset ℕ} (h : Rules 2335 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g70051 : 70051 ∈ P := h.two 70051 prime70051 (by decide) (by decide +kernel)
  have g83 : 83 ∈ P := h.edge 83 70051 prime83 (by decide) g70051 (by decide)
  exact (by decide : 41 ≠ 83) (h.unique 7 41 83 prime7 (by decide) g41 g83 (by decide) (by decide))


private theorem rule2339 {P : Finset ℕ} (h : Rules 2339 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g18713 : 18713 ∈ P := h.two 18713 prime18713 (by decide) (by decide +kernel)
  have g3119 : 3119 ∈ P := h.edge 3119 18713 prime3119 (by decide) g18713 (by decide)
  have g13 : 13 ∈ P := h.edge 13 3119 prime13 (by decide) g3119 (by decide)
  exact (by decide : 41 ≠ 13) (h.unique 7 41 13 prime7 (by decide) g41 g13 (by decide) (by decide))


private theorem rule2341 {P : Finset ℕ} (h : Rules 2341 P) : False := by
  have g224737 : 224737 ∈ P := h.two 224737 prime224737 (by decide) (by decide +kernel)
  have g3037 : 3037 ∈ P := h.edge 3037 224737 prime3037 (by decide) g224737 (by decide)
  exact h.square 7 3037 prime7 (by decide) g3037 (by decide)


private theorem rule2347 {P : Finset ℕ} (h : Rules 2347 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g14083 : 14083 ∈ P := h.two 14083 prime14083 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 14083) (h.unique 7 41 14083 prime7 (by decide) g41 g14083 (by decide) (by decide))


private theorem rule2353 {P : Finset ℕ} (h : Rules 2353 P) : False := by
  have g155299 : 155299 ∈ P := h.two 155299 prime155299 (by decide) (by decide +kernel)
  exact h.square 5 155299 prime5 (by decide) g155299 (by decide)


private theorem rule2361 {P : Finset ℕ} (h : Rules 2361 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g113329 : 113329 ∈ P := h.two 113329 prime113329 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 113329) (h.unique 7 41 113329 prime7 (by decide) g41 g113329 (by decide) (by decide))


private theorem rule2381 {P : Finset ℕ} (h : Rules 2381 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g228577 : 228577 ∈ P := h.two 228577 prime228577 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 228577) (h.unique 7 41 228577 prime7 (by decide) g41 g228577 (by decide) (by decide))


private theorem rule2383 {P : Finset ℕ} (h : Rules 2383 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g57193 : 57193 ∈ P := h.two 57193 prime57193 (by decide) (by decide +kernel)
  have g28597 : 28597 ∈ P := h.edge 28597 57193 prime28597 (by decide) g57193 (by decide)
  have g181 : 181 ∈ P := h.edge 181 28597 prime181 (by decide) g28597 (by decide)
  exact (by decide : 41 ≠ 181) (h.unique 7 41 181 prime7 (by decide) g41 g181 (by decide) (by decide))


private theorem rule2393 {P : Finset ℕ} (h : Rules 2393 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g4787 : 4787 ∈ P := h.two 4787 prime4787 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 4787) (h.unique 7 41 4787 prime7 (by decide) g41 g4787 (by decide) (by decide))


private theorem rule2399 {P : Finset ℕ} (h : Rules 2399 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g33587 : 33587 ∈ P := h.two 33587 prime33587 (by decide) (by decide +kernel)
  have g311 : 311 ∈ P := h.edge 311 33587 prime311 (by decide) g33587 (by decide)
  have g13 : 13 ∈ P := h.edge 13 311 prime13 (by decide) g311 (by decide)
  exact (by decide : 41 ≠ 13) (h.unique 7 41 13 prime7 (by decide) g41 g13 (by decide) (by decide))


private theorem rule2429 {P : Finset ℕ} (h : Rules 2429 P) : False := by
  have g19433 : 19433 ∈ P := h.two 19433 prime19433 (by decide) (by decide +kernel)
  exact h.noThree 19433 g19433 (by decide)


private theorem rule2435 {P : Finset ℕ} (h : Rules 2435 P) : False := by
  have g58441 : 58441 ∈ P := h.two 58441 prime58441 (by decide) (by decide +kernel)
  have g29221 : 29221 ∈ P := h.edge 29221 58441 prime29221 (by decide) g58441 (by decide)
  have g769 : 769 ∈ P := h.edge 769 29221 prime769 (by decide) g29221 (by decide)
  exact h.noTwo 11 769 prime11 (by decide) g769 (by decide +kernel) (by decide)


private theorem rule2439 {P : Finset ℕ} (h : Rules 2439 P) : False := by
  have g131707 : 131707 ∈ P := h.two 131707 prime131707 (by decide) (by decide +kernel)
  exact h.noTwo 19 131707 prime19 (by decide) g131707 (by decide +kernel) (by decide)


private theorem rule2447 {P : Finset ℕ} (h : Rules 2447 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g19577 : 19577 ∈ P := h.two 19577 prime19577 (by decide) (by decide +kernel)
  have g13 : 13 ∈ P := h.edge 13 19577 prime13 (by decide) g19577 (by decide)
  exact (by decide : 41 ≠ 13) (h.unique 7 41 13 prime7 (by decide) g41 g13 (by decide) (by decide))


private theorem rule2477 {P : Finset ℕ} (h : Rules 2477 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g118897 : 118897 ∈ P := h.two 118897 prime118897 (by decide) (by decide +kernel)
  have g13 : 13 ∈ P := h.edge 13 118897 prime13 (by decide) g118897 (by decide)
  exact (by decide : 41 ≠ 13) (h.unique 7 41 13 prime7 (by decide) g41 g13 (by decide) (by decide))


private theorem rule2491 {P : Finset ℕ} (h : Rules 2491 P) : False := by
  have g41 : 41 ∈ P := h.three
  have g39857 : 39857 ∈ P := h.two 39857 prime39857 (by decide) (by decide +kernel)
  exact (by decide : 41 ≠ 39857) (h.unique 7 41 39857 prime7 (by decide) g41 g39857 (by decide) (by decide))


private theorem rule2493 {P : Finset ℕ} (h : Rules 2493 P) : False := by
  have g19 : 19 ∈ P := h.two 19 prime19 (by decide) (by decide +kernel)
  have g4987 : 4987 ∈ P := h.two 4987 prime4987 (by decide) (by decide +kernel)
  have g29 : 29 ∈ P := h.edge 29 4987 prime29 (by decide) g4987 (by decide)
  exact (by decide : 19 ≠ 29) (h.unique 5 19 29 prime5 (by decide) g19 g29 (by decide) (by decide))

def witnesses : List {d : ℕ // ∀ P, Rules d P → False} := [
  ⟨15, fun _ => rule15⟩,
  ⟨17, fun _ => rule17⟩,
  ⟨19, fun _ => rule19⟩,
  ⟨25, fun _ => rule25⟩,
  ⟨27, fun _ => rule27⟩,
  ⟨33, fun _ => rule33⟩,
  ⟨35, fun _ => rule35⟩,
  ⟨37, fun _ => rule37⟩,
  ⟨41, fun _ => rule41⟩,
  ⟨59, fun _ => rule59⟩,
  ⟨63, fun _ => rule63⟩,
  ⟨65, fun _ => rule65⟩,
  ⟨69, fun _ => rule69⟩,
  ⟨77, fun _ => rule77⟩,
  ⟨83, fun _ => rule83⟩,
  ⟨91, fun _ => rule91⟩,
  ⟨97, fun _ => rule97⟩,
  ⟨107, fun _ => rule107⟩,
  ⟨113, fun _ => rule113⟩,
  ⟨117, fun _ => rule117⟩,
  ⟨121, fun _ => rule121⟩,
  ⟨131, fun _ => rule131⟩,
  ⟨143, fun _ => rule143⟩,
  ⟨149, fun _ => rule149⟩,
  ⟨155, fun _ => rule155⟩,
  ⟨157, fun _ => rule157⟩,
  ⟨159, fun _ => rule159⟩,
  ⟨201, fun _ => rule201⟩,
  ⟨213, fun _ => rule213⟩,
  ⟨227, fun _ => rule227⟩,
  ⟨233, fun _ => rule233⟩,
  ⟨253, fun _ => rule253⟩,
  ⟨261, fun _ => rule261⟩,
  ⟨263, fun _ => rule263⟩,
  ⟨267, fun _ => rule267⟩,
  ⟨279, fun _ => rule279⟩,
  ⟨283, fun _ => rule283⟩,
  ⟨293, fun _ => rule293⟩,
  ⟨299, fun _ => rule299⟩,
  ⟨309, fun _ => rule309⟩,
  ⟨319, fun _ => rule319⟩,
  ⟨329, fun _ => rule329⟩,
  ⟨331, fun _ => rule331⟩,
  ⟨335, fun _ => rule335⟩,
  ⟨337, fun _ => rule337⟩,
  ⟨365, fun _ => rule365⟩,
  ⟨367, fun _ => rule367⟩,
  ⟨373, fun _ => rule373⟩,
  ⟨377, fun _ => rule377⟩,
  ⟨381, fun _ => rule381⟩,
  ⟨395, fun _ => rule395⟩,
  ⟨397, fun _ => rule397⟩,
  ⟨403, fun _ => rule403⟩,
  ⟨419, fun _ => rule419⟩,
  ⟨421, fun _ => rule421⟩,
  ⟨445, fun _ => rule445⟩,
  ⟨461, fun _ => rule461⟩,
  ⟨473, fun _ => rule473⟩,
  ⟨479, fun _ => rule479⟩,
  ⟨499, fun _ => rule499⟩,
  ⟨505, fun _ => rule505⟩,
  ⟨511, fun _ => rule511⟩,
  ⟨517, fun _ => rule517⟩,
  ⟨529, fun _ => rule529⟩,
  ⟨537, fun _ => rule537⟩,
  ⟨541, fun _ => rule541⟩,
  ⟨543, fun _ => rule543⟩,
  ⟨545, fun _ => rule545⟩,
  ⟨557, fun _ => rule557⟩,
  ⟨569, fun _ => rule569⟩,
  ⟨577, fun _ => rule577⟩,
  ⟨579, fun _ => rule579⟩,
  ⟨607, fun _ => rule607⟩,
  ⟨609, fun _ => rule609⟩,
  ⟨617, fun _ => rule617⟩,
  ⟨623, fun _ => rule623⟩,
  ⟨635, fun _ => rule635⟩,
  ⟨641, fun _ => rule641⟩,
  ⟨657, fun _ => rule657⟩,
  ⟨659, fun _ => rule659⟩,
  ⟨661, fun _ => rule661⟩,
  ⟨669, fun _ => rule669⟩,
  ⟨671, fun _ => rule671⟩,
  ⟨685, fun _ => rule685⟩,
  ⟨713, fun _ => rule713⟩,
  ⟨723, fun _ => rule723⟩,
  ⟨727, fun _ => rule727⟩,
  ⟨751, fun _ => rule751⟩,
  ⟨755, fun _ => rule755⟩,
  ⟨769, fun _ => rule769⟩,
  ⟨793, fun _ => rule793⟩,
  ⟨803, fun _ => rule803⟩,
  ⟨807, fun _ => rule807⟩,
  ⟨809, fun _ => rule809⟩,
  ⟨815, fun _ => rule815⟩,
  ⟨821, fun _ => rule821⟩,
  ⟨841, fun _ => rule841⟩,
  ⟨869, fun _ => rule869⟩,
  ⟨877, fun _ => rule877⟩,
  ⟨881, fun _ => rule881⟩,
  ⟨883, fun _ => rule883⟩,
  ⟨887, fun _ => rule887⟩,
  ⟨895, fun _ => rule895⟩,
  ⟨899, fun _ => rule899⟩,
  ⟨903, fun _ => rule903⟩,
  ⟨909, fun _ => rule909⟩,
  ⟨933, fun _ => rule933⟩,
  ⟨947, fun _ => rule947⟩,
  ⟨949, fun _ => rule949⟩,
  ⟨959, fun _ => rule959⟩,
  ⟨965, fun _ => rule965⟩,
  ⟨973, fun _ => rule973⟩,
  ⟨977, fun _ => rule977⟩,
  ⟨979, fun _ => rule979⟩,
  ⟨981, fun _ => rule981⟩,
  ⟨989, fun _ => rule989⟩,
  ⟨1013, fun _ => rule1013⟩,
  ⟨1021, fun _ => rule1021⟩,
  ⟨1027, fun _ => rule1027⟩,
  ⟨1029, fun _ => rule1029⟩,
  ⟨1039, fun _ => rule1039⟩,
  ⟨1049, fun _ => rule1049⟩,
  ⟨1055, fun _ => rule1055⟩,
  ⟨1103, fun _ => rule1103⟩,
  ⟨1133, fun _ => rule1133⟩,
  ⟨1151, fun _ => rule1151⟩,
  ⟨1157, fun _ => rule1157⟩,
  ⟨1167, fun _ => rule1167⟩,
  ⟨1169, fun _ => rule1169⟩,
  ⟨1171, fun _ => rule1171⟩,
  ⟨1181, fun _ => rule1181⟩,
  ⟨1229, fun _ => rule1229⟩,
  ⟨1233, fun _ => rule1233⟩,
  ⟨1237, fun _ => rule1237⟩,
  ⟨1249, fun _ => rule1249⟩,
  ⟨1253, fun _ => rule1253⟩,
  ⟨1281, fun _ => rule1281⟩,
  ⟨1283, fun _ => rule1283⟩,
  ⟨1289, fun _ => rule1289⟩,
  ⟨1293, fun _ => rule1293⟩,
  ⟨1307, fun _ => rule1307⟩,
  ⟨1313, fun _ => rule1313⟩,
  ⟨1317, fun _ => rule1317⟩,
  ⟨1327, fun _ => rule1327⟩,
  ⟨1329, fun _ => rule1329⟩,
  ⟨1355, fun _ => rule1355⟩,
  ⟨1359, fun _ => rule1359⟩,
  ⟨1361, fun _ => rule1361⟩,
  ⟨1393, fun _ => rule1393⟩,
  ⟨1399, fun _ => rule1399⟩,
  ⟨1401, fun _ => rule1401⟩,
  ⟨1421, fun _ => rule1421⟩,
  ⟨1451, fun _ => rule1451⟩,
  ⟨1467, fun _ => rule1467⟩,
  ⟨1477, fun _ => rule1477⟩,
  ⟨1481, fun _ => rule1481⟩,
  ⟨1499, fun _ => rule1499⟩,
  ⟨1507, fun _ => rule1507⟩,
  ⟨1509, fun _ => rule1509⟩,
  ⟨1511, fun _ => rule1511⟩,
  ⟨1523, fun _ => rule1523⟩,
  ⟨1541, fun _ => rule1541⟩,
  ⟨1557, fun _ => rule1557⟩,
  ⟨1559, fun _ => rule1559⟩,
  ⟨1567, fun _ => rule1567⟩,
  ⟨1571, fun _ => rule1571⟩,
  ⟨1579, fun _ => rule1579⟩,
  ⟨1603, fun _ => rule1603⟩,
  ⟨1609, fun _ => rule1609⟩,
  ⟨1613, fun _ => rule1613⟩,
  ⟨1621, fun _ => rule1621⟩,
  ⟨1661, fun _ => rule1661⟩,
  ⟨1669, fun _ => rule1669⟩,
  ⟨1673, fun _ => rule1673⟩,
  ⟨1679, fun _ => rule1679⟩,
  ⟨1687, fun _ => rule1687⟩,
  ⟨1713, fun _ => rule1713⟩,
  ⟨1733, fun _ => rule1733⟩,
  ⟨1735, fun _ => rule1735⟩,
  ⟨1745, fun _ => rule1745⟩,
  ⟨1765, fun _ => rule1765⟩,
  ⟨1769, fun _ => rule1769⟩,
  ⟨1773, fun _ => rule1773⟩,
  ⟨1779, fun _ => rule1779⟩,
  ⟨1781, fun _ => rule1781⟩,
  ⟨1789, fun _ => rule1789⟩,
  ⟨1793, fun _ => rule1793⟩,
  ⟨1795, fun _ => rule1795⟩,
  ⟨1797, fun _ => rule1797⟩,
  ⟨1823, fun _ => rule1823⟩,
  ⟨1837, fun _ => rule1837⟩,
  ⟨1839, fun _ => rule1839⟩,
  ⟨1889, fun _ => rule1889⟩,
  ⟨1895, fun _ => rule1895⟩,
  ⟨1897, fun _ => rule1897⟩,
  ⟨1903, fun _ => rule1903⟩,
  ⟨1915, fun _ => rule1915⟩,
  ⟨1933, fun _ => rule1933⟩,
  ⟨1967, fun _ => rule1967⟩,
  ⟨1973, fun _ => rule1973⟩,
  ⟨1991, fun _ => rule1991⟩,
  ⟨2027, fun _ => rule2027⟩,
  ⟨2031, fun _ => rule2031⟩,
  ⟨2045, fun _ => rule2045⟩,
  ⟨2049, fun _ => rule2049⟩,
  ⟨2069, fun _ => rule2069⟩,
  ⟨2077, fun _ => rule2077⟩,
  ⟨2081, fun _ => rule2081⟩,
  ⟨2101, fun _ => rule2101⟩,
  ⟨2103, fun _ => rule2103⟩,
  ⟨2117, fun _ => rule2117⟩,
  ⟨2121, fun _ => rule2121⟩,
  ⟨2129, fun _ => rule2129⟩,
  ⟨2141, fun _ => rule2141⟩,
  ⟨2155, fun _ => rule2155⟩,
  ⟨2165, fun _ => rule2165⟩,
  ⟨2171, fun _ => rule2171⟩,
  ⟨2177, fun _ => rule2177⟩,
  ⟨2191, fun _ => rule2191⟩,
  ⟨2195, fun _ => rule2195⟩,
  ⟨2197, fun _ => rule2197⟩,
  ⟨2201, fun _ => rule2201⟩,
  ⟨2203, fun _ => rule2203⟩,
  ⟨2215, fun _ => rule2215⟩,
  ⟨2217, fun _ => rule2217⟩,
  ⟨2221, fun _ => rule2221⟩,
  ⟨2239, fun _ => rule2239⟩,
  ⟨2249, fun _ => rule2249⟩,
  ⟨2259, fun _ => rule2259⟩,
  ⟨2271, fun _ => rule2271⟩,
  ⟨2273, fun _ => rule2273⟩,
  ⟨2279, fun _ => rule2279⟩,
  ⟨2285, fun _ => rule2285⟩,
  ⟨2335, fun _ => rule2335⟩,
  ⟨2339, fun _ => rule2339⟩,
  ⟨2341, fun _ => rule2341⟩,
  ⟨2347, fun _ => rule2347⟩,
  ⟨2353, fun _ => rule2353⟩,
  ⟨2361, fun _ => rule2361⟩,
  ⟨2381, fun _ => rule2381⟩,
  ⟨2383, fun _ => rule2383⟩,
  ⟨2393, fun _ => rule2393⟩,
  ⟨2399, fun _ => rule2399⟩,
  ⟨2429, fun _ => rule2429⟩,
  ⟨2435, fun _ => rule2435⟩,
  ⟨2439, fun _ => rule2439⟩,
  ⟨2447, fun _ => rule2447⟩,
  ⟨2477, fun _ => rule2477⟩,
  ⟨2491, fun _ => rule2491⟩,
  ⟨2493, fun _ => rule2493⟩]

def excluded : List ℕ := witnesses.map Subtype.val

theorem exponent_exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hex : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3 % 8 = 4) :
    ∀ d ∈ excluded, padicValNat 2 n % (2*d) ≠ d := by
  intro d hd eq
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hd
  obtain ⟨P,hP⟩ := get_rules hn hex he eq
  exact w.property P hP

theorem distinct_exclusions : excluded.length = 250 ∧ excluded.Nodup := by decide +kernel

#print axioms exponent_exclusions
#print axioms distinct_exclusions
end UnitaryExponentSieve
