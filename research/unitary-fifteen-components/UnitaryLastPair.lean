import Mathlib

namespace UnitaryComponents

/-- Completing an abundancy product by two remaining components. -/
theorem last_pair_factors {P D U Q : ℤ}
    (h : P * (U + 1) * (Q + 1) = 2 * D * U * Q) :
    ((2*D-P)*U-P) * ((2*D-P)*Q-P) = 2*D*P := by
  linear_combination (P-2*D)*h

/-- The power-of-two search terminates at an explicit integer bound. -/
theorem last_pair_bound {P D U Q : ℤ}
    (hp : 0 < P) (hu : 0 < U) (hq : 0 < Q)
    (h : P * (U+1) * (Q+1) = 2*D*U*Q) :
    (2*D-P)*U ≤ P+2*D*P := by
  have hpU : 0 < P*(U+1) := mul_pos hp (by omega)
  have hpQ : 0 < P*(Q+1) := mul_pos hp (by omega)
  have eq₁ : ((2*D-P)*U-P)*Q = P*(U+1) := by linear_combination -h
  have eq₂ : ((2*D-P)*Q-P)*U = P*(Q+1) := by linear_combination -h
  have pos₁ : 0 < (2*D-P)*U-P := pos_of_mul_pos_left (eq₁.symm ▸ hpU) (le_of_lt hq)
  have pos₂ : 0 < (2*D-P)*Q-P := pos_of_mul_pos_left (eq₂.symm ▸ hpQ) (le_of_lt hu)
  have cmp := mul_le_mul_of_nonneg_left (show 1 ≤ (2*D-P)*Q-P by omega) pos₁.le
  rw [mul_one, last_pair_factors h] at cmp
  omega

#print axioms last_pair_factors
#print axioms last_pair_bound
end UnitaryComponents
