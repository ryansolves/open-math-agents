import Mathlib

/-! The missing-pair argument in the classification of the 58-edge optimizers. -/
namespace DisjointUnionShapeBudget
open Finset

private def slope (D : ℕ) := if D≤31 then 6 else if D≤37 then 8 else if D≤42 then 48-D else 3
private def scale (D : ℕ) := if 38≤D ∧ D≤42 then 2 else 1
private def intercept (D : ℕ) := if D≤31 then 115-D else if D≤37 then 141-D
  else if D≤42 then 13*(48-D) else 38
private def low (D : ℕ) := if D≤34 then 13 else if D≤37 then 12 else 11

/-- Req is the smallest allowed degree of a center after deleting a vertex
of degree k, as implied by the certified eleven-vertex bounds. -/
private def req (k : ℕ) := if k≤11 then 38 else if k≤12 then 35 else if k≤13 then 27
  else if k≤14 then 21 else 0

private theorem row {D k m : ℕ} (first : 27≤D) (last : D≤43)
    (minimum : low D ≤ k) (rest : D+k+10*low D ≤ 174)
    (missing : 174-D-10*low D < req k → 10+req k ≤ m+D) :
    intercept D ≤ scale D*m + slope D*k := by
  interval_cases D <;> simp [intercept,scale,slope,low,req] at * <;>
    split_ifs at missing <;> omega

theorem missing_pair_contradiction (D : ℕ) (d m : Fin 11 → ℕ)
    (first : 27 ≤ D) (last : D ≤ 43)
    (degreeSum : (∑ y, d y) + D = 174)
    (missingSum : (∑ y, m y) = 2*(55-D))
    (minimum : ∀ y, (if D≤34 then 13 else if D≤37 then 12 else 11) ≤ d y)
    (rest : ∀ y, D+d y+10*(if D≤34 then 13 else if D≤37 then 12 else 11) ≤ 174)
    (link : ∀ y, let k := d y
      let r := if k≤11 then 38 else if k≤12 then 35 else if k≤13 then 27
        else if k≤14 then 21 else 0
      174-D-10*(if D≤34 then 13 else if D≤37 then 12 else 11) < r →
        10+r ≤ m y+D) : False := by
  have point (y : Fin 11) := row first last (minimum y) (rest y) (link y)
  have h := sum_le_sum (s := (univ : Finset (Fin 11))) (fun y _ => point y)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, missingSum] at h
  interval_cases D <;> simp [intercept,scale,slope] at h <;> omega

#print axioms missing_pair_contradiction
end DisjointUnionShapeBudget
