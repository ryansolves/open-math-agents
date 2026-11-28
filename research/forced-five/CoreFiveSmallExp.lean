import Mathlib

namespace SingleThreeCore
open Finset

theorem card_le_exponent {a e : ℕ} {P : Finset ℕ} (pr : ∀ p∈P,p.Prime ∧ 7 ≤ p)
    (E : (2^a+1)*(1+3^e)*(∏ p∈P,(p+1)) = 2^(a+1)*3^e*(∏ p∈P,p)) :
    P.card ≤ a := by
  have odds : ∀ p ∈ P, Odd p := fun p hp =>
    (pr p hp).1.odd_of_ne_two (by have := (pr p hp).2; omega)
  have evenProd : 2^P.card ∣ (∏ p∈P,(p+1)) := by
    simpa using Finset.prod_dvd_prod_of_dvd (s:=P) (fun _ => 2) (fun p => p+1)
      (fun p hp => by obtain ⟨k,hk⟩ := odds p hp; omega)
  have o3 : Odd (3^e) := (show Odd (3:ℕ) by decide).pow
  have even3 : 2 ∣ 1+3^e := by obtain ⟨k,hk⟩ := o3; omega
  have both := Nat.mul_dvd_mul evenProd even3
  have total : 2^(P.card+1) ∣ 2^(a+1)*(3^e*(∏ p∈P,p)) := by
    rw [← Nat.mul_assoc, ← E, pow_succ]
    rw [Nat.mul_assoc, Nat.mul_comm (1+3^e) _]
    exact dvd_mul_of_dvd_right both _
  have co : (2:ℕ).Coprime (3^e*(∏ p∈P,p)) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro hd
    rcases Nat.prime_two.dvd_mul.mp hd with h | h
    · obtain ⟨k,hk⟩ := o3
      omega
    · obtain ⟨p,hp,dv⟩ := Nat.prime_two.prime.exists_mem_finset_dvd h
      obtain ⟨k,hk⟩ := odds p hp
      omega
  have dv := (co.pow_left (P.card+1)).dvd_of_dvd_mul_right total
  have le := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp dv
  omega

theorem small_exponent_impossible {a e : ℕ} {P : Finset ℕ} (pr : ∀ p∈P,p.Prime ∧ 7 ≤ p)
    (ha : 1 ≤ a) (sa : a ≤ 4) (he : 3 ≤ e)
    (E : (2^a+1)*(1+3^e)*(∏ p∈P,(p+1)) = 2^(a+1)*3^e*(∏ p∈P,p)) : False := by
  have card := card_le_exponent pr E
  have each (i : ℕ) (hi : i∈P) : ((i:ℚ)+1)/i ≤ 8/7 := by
    have pi : (7:ℚ) ≤ i := by exact_mod_cast (pr i hi).2
    apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
    linarith
  have ratio := Finset.prod_le_prod (g:=fun _ : ℕ => (8/7:ℚ))
    (fun i (_ : i∈P) => by positivity : ∀ i∈P, (0:ℚ) ≤ ((i:ℚ)+1)/i) each
  simp only [Finset.prod_const] at ratio
  have small := ratio.trans (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 8/7) card)
  rw [Finset.prod_div_distrib] at small
  have pos : 0 < ∏ i∈P,(i:ℚ) := Finset.prod_pos (fun i hi => by exact_mod_cast (pr i hi).1.pos)
  have mul := (div_le_iff₀ pos).mp small
  have eq : ((2:ℚ)^a+1)*(1+3^e)*(∏ i∈P,((i:ℚ)+1)) =
      2^(a+1)*3^e*(∏ i∈P,(i:ℚ)) := by
    have eq := congrArg (fun z : ℕ => (z:ℚ)) E
    push_cast at eq
    exact eq
  have big : (27:ℚ) ≤ 3^e := by
    exact_mod_cast (show (3:ℕ)^3 ≤ 3^e from Nat.pow_le_pow_right (by decide) he)
  have gt : 0 < (3:ℚ)^e * (∏ i∈P,(i:ℚ)) := by positivity
  have lower := mul_le_mul_of_nonneg_right big pos.le
  have squeezed := mul_le_mul_of_nonneg_left mul
    (by positivity : 0 ≤ ((2:ℚ)^a+1)*(1+3^e))
  rw [eq] at squeezed
  interval_cases a <;> norm_num at squeezed <;> nlinarith only [squeezed,lower,pos]

#print axioms card_le_exponent
#print axioms small_exponent_impossible
end SingleThreeCore
