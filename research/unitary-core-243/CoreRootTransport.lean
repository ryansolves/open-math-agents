import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.Fermat

namespace CoreRootTransport

theorem mod_three_factor (n : ℕ) : n % 3 = 2 → ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  induction n using induction_on_primes with
  | zero => norm_num
  | one => norm_num
  | prime_mul p a hp ih =>
    intro h
    rw [Nat.mul_mod] at h
    have hp3 := Nat.mod_lt p (by decide : 0 < 3)
    have ha3 := Nat.mod_lt a (by decide : 0 < 3)
    by_cases h2 : p % 3 = 2
    · exact ⟨p,hp,dvd_mul_right _ _,h2⟩
    · have ha : a % 3 = 2 := by
        interval_cases x : p % 3 <;> interval_cases y : a % 3 <;> simp_all
      obtain ⟨r,hr,hd,hm⟩ := ih ha
      exact ⟨r,hr,hd.mul_left _,hm⟩

theorem root_of_eight {m : ℕ} (hm : 0 < m) (h8 : 8 ∣ m) :
    ∃ r : ℕ, r.Prime ∧ r ∣ 2^m+1 ∧ r % 3 = 2 ∧ r % 16 = 1 := by
  obtain ⟨b,rfl⟩ := h8
  have ht : 2^(8*b) % 3 = 1 := by
    rw [pow_mul, Nat.pow_mod (2^8) b 3]
    norm_num
  have ht' : (2^(8*b)+1) % 3 = 2 := by omega
  obtain ⟨r,hr,hd,htwo⟩ := mod_three_factor _ ht'
  have hr2 : r ≠ 2 := by
    rintro rfl
    have he : 2 ∣ 2^(8*b) := dvd_pow_self 2 (by omega)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right he).mp hd)
  have hpow : r ∣ (2^b)^(2^3)+1 := by
    rw [← pow_mul, Nat.mul_comm b]; exact hd
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hr hr2 hpow
  refine ⟨r,hr,hd,htwo,?_⟩
  norm_num at hk
  omega

theorem erase_budget {P : Finset ℕ} {r : ℕ} (hr : r ∈ P) (h3 : 3 ∣ r+1)
    (budget : ¬ 3^6 ∣ ∏ p ∈ P, (p+1)) : ¬ 3^5 ∣ ∏ p ∈ P.erase r, (p+1) := by
  intro h
  apply budget
  rw [← Finset.mul_prod_erase P (fun p => p+1) hr]
  exact (show 3 * 3^5 ∣ (r+1) * _ from Nat.mul_dvd_mul h3 h)

theorem erase_closed {P : Finset ℕ} {r : ℕ}
    (closed : ∀ p ∈ P, ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → q ∈ P)
    (no_source : ∀ p ∈ P, ¬r ∣ p+1) :
    ∀ p ∈ P.erase r, ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → q ∈ P.erase r := by
  intro p hp q hq h2 h3 hd
  have hp' := Finset.mem_of_mem_erase hp
  exact Finset.mem_erase.mpr ⟨fun h => no_source p hp' (h ▸ hd), closed p hp' q hq h2 h3 hd⟩

#print axioms root_of_eight
#print axioms erase_budget
#print axioms erase_closed
end CoreRootTransport

