import CoreFiveConclusion
import CoreFiveSmallExp
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace SingleThreeCore

lemma deficit_contradiction {a b T D : ℕ} (ha : 32 ≤ a) (hb : 27 ≤ b)
    (hd : 0 < D) (ht : 100*T ≤ 187*D)
    (equation : (a+1)*(b+1)*T = 2*a*b*D) : False := by
  have small : 187*((a+1)*(b+1)) < 200*a*b := by
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
    nlinarith [Nat.zero_le (x*y)]
  have left := Nat.mul_le_mul_left ((a+1)*(b+1)) ht
  have right := Nat.mul_lt_mul_of_pos_right small hd
  nlinarith only [left, right, congrArg (fun k : ℕ => 100*k) equation]

/-- If three is the only repeated odd prime, five divides the unitary perfect number. -/
theorem forced_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hex : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) : 5 ∣ n := by
  by_contra no5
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
  have hdvd : ∀ p ∈ P, p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have hab : 5 ∉ P := fun h => no5 (hdvd 5 h)
  have he3 : 3 ≤ n.factorization 3 := by
    by_contra! hsmall
    have eq : n.factorization 3=2 := by omega
    apply hab
    exact S7 5 (by decide) (by decide) (outside (by decide)) (by rw [eq]; decide)
  have hlow : ∀ p ∈ P, p.Prime ∧ 7 ≤ p := by
    intro p hp
    obtain ⟨pr,ne2⟩ := hP p hp
    have ne3 : p ≠ 3 := fun h => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr h)
    have ne5 : p ≠ 5 := fun h => hab (h ▸ hp)
    refine ⟨pr, ?_⟩
    by_contra! h
    have smallPrime : ∀ q : ℕ, q ≤ 6 → q.Prime → q=2 ∨ q=3 ∨ q=5 := by
      intro q hq prq
      revert prq
      interval_cases q <;> decide
    rcases smallPrime p (by omega) pr with h | h | h <;> contradiction
  have aPos : 1 ≤ padicValNat 2 n := by
    rw [← Nat.factorization_def n Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd hn0 (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn)
  by_cases ha : padicValNat 2 n ≤ 4
  · exact small_exponent_impossible hlow aPos ha he3 E
  have bound := prime_set_abundancy P hlow
    (fun c pr hc => S1 c pr (by omega) (outside (by omega)))
    (fun c pr hc => S3 c pr (by omega) (outside (by omega)))
  have denom : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (hP p hp).1.pos)
  have hpow : 32 ≤ 2^padicValNat 2 n :=
    (show 2^5 ≤ 2^padicValNat 2 n from Nat.pow_le_pow_right (by decide) (by omega))
  have tpow : 27 ≤ 3^(n.factorization 3) :=
    (show 3^3 ≤ 3^(n.factorization 3) from Nat.pow_le_pow_right (by decide) he3)
  apply deficit_contradiction hpow tpow denom bound
  rw [Nat.add_comm 1 (3^(n.factorization 3)), pow_succ 2 (padicValNat 2 n),
    Nat.mul_comm (2^padicValNat 2 n) 2] at E
  exact E

#print axioms forced_five
end SingleThreeCore
