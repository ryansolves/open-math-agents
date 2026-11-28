import Mathlib

namespace LadderParking

/-- Bounds on the end-arrival factor and the Fibonacci ratio of a side segment. -/
def Side (q r : ℝ) : Prop :=
  (0 ≤ q ∧ q ≤ 2 / 3 ∧ 0 ≤ r ∧ r ≤ 5 / 3) ∨ (q = 3 / 5 ∧ r = 2)

private theorem bound_product (u v x y U V X Y : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (bu : u ≤ U) (bv : v ≤ V) (bx : x ≤ X) (by' : y ≤ Y) :
    u * v * (1 + x * y) ≤ U * V * (1 + X * Y) := by
  have huv := mul_le_mul bu bv hv (hu.trans bu)
  have hxy := mul_le_mul bx by' hy (hx.trans bx)
  exact mul_le_mul huv (by linarith only [hxy])
    (by linarith [mul_nonneg hx hy]) (mul_nonneg (hu.trans bu) (hv.trans bv))

/-- Exact arithmetic comparison after cutting a column in the two parking models. -/
theorem relative_vacancy {u v x y : ℝ} (left : Side u x) (right : Side v y) :
    u * v / 2 * (1 + x * y) ≤ 9 / 10 := by
  rcases left with ⟨hu, bu, hx, bx⟩ | ⟨rfl, rfl⟩ <;>
    rcases right with ⟨hv, bv, hy, by'⟩ | ⟨rfl, rfl⟩
  · linarith [bound_product _ _ _ _ _ _ _ _ hu hv hx hy bu bv bx by']
  · have h := bound_product u (3/5) x 2 (2/3) (3/5) (5/3) 2 hu (by norm_num)
        hx (by norm_num) bu (le_refl _) bx (le_refl _)
    linarith
  · have h := bound_product (3/5) v 2 y (3/5) (2/3) 2 (5/3) (by norm_num)
        hv (by norm_num) hy (le_refl _) bv (le_refl _) by'
    linarith
  · norm_num

theorem sharp : (3/5 : ℝ) ^ 2 / 2 / (1 / (1 + 2^2)) = 9/10 := by norm_num

#print axioms relative_vacancy
#print axioms sharp

end LadderParking
