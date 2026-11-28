import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity

/-! Transfer odd prime powers from the exponent of a full component to the
factorization of a unitary perfect number. -/

namespace UnitaryExponentTransfer

theorem lift {p x m k : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hm : p^k ∣ m) (hx : p ∣ x^m+1) : p^(k+1) ∣ x^m+1 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := hm
  rw [ht, Nat.mul_comm (p^k) t, pow_mul] at hx ⊢
  have base : p ∣ x^t+1 := by
    rw [← ZMod.natCast_eq_zero_iff] at hx ⊢
    push_cast at hx ⊢
    simpa only [ZMod.pow_card_pow] using hx
  have non : ¬p ∣ x^t := by
    intro div
    have := (Nat.dvd_add_right div).mp base
    exact hp.not_dvd_one this
  have odd := hp.odd_of_ne_two h2
  have lifted := padicValNat.pow_add_pow odd (y:=1) base non (odd.pow (n:=k))
  simp only [one_pow, padicValNat.prime_pow] at lifted
  have atLeast : 1 ≤ padicValNat p (x^t+1) := by
    apply (padicValNat_dvd_iff_le (by omega : x^t+1 ≠ 0)).mp
    simpa using base
  exact (padicValNat_dvd_iff_le (by positivity)).mpr (by omega)

theorem component_transfer {n r p k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r ∈ n.primeFactors) (hp : p.Prime) (h2 : p ≠ 2)
    (hk : p^k ∣ n.factorization r) (hd : p ∣ r^(n.factorization r)+1) :
    p^(k+1) ∣ n := by
  have h := lift hp h2 hk hd
  have comp := Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) hr
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn] at comp
  rw [Nat.add_comm 1] at comp
  have cop : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr h2
  exact (cop.pow_left (k+1)).dvd_of_dvd_mul_left (h.trans comp)

theorem single_three_exponent {n r p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hex : ∀ q, q.Prime ∧ q≠2 ∧ q^2 ∣ n ↔ q=3)
    (hr : r ∈ n.primeFactors) (hp : p.Prime) (h2 : p≠2)
    (hd : p ∣ Nat.gcd (n.factorization r) (r^(n.factorization r)+1)) : p=3 := by
  obtain ⟨hf,hs⟩ := Nat.dvd_gcd_iff.mp hd
  exact (hex p).mp ⟨hp,h2,component_transfer (k:=1) hn hr hp h2 (by simpa) hs⟩

#print axioms lift
#print axioms component_transfer
#print axioms single_three_exponent
end UnitaryExponentTransfer
