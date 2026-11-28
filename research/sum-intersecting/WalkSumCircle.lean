import Mathlib

namespace SumCircle

/-- The number of frequencies that land in the middle third at angle t / D. -/
def hitCount (s : List ℕ) (D t : ℕ) : ℕ :=
  (s.filter fun x => D ≤ 3 * ((x*t) % D) ∧ 3 * ((x*t) % D) < 2*D).length

def histogram (s : List ℕ) (D : ℕ) : List ℕ :=
  (List.range (s.length+1)).map fun j =>
    ((List.range D).filter fun t => hitCount s D t = j).length

def weighted (c : ℕ → ℝ) (j : ℕ) : List ℕ → ℝ
  | [] => 0
  | a :: tail => a*c j + weighted c (j+1) tail

/-- On a common grid, this is the unnormalized spectral inequality. -/
def test (c : ℕ → ℝ) (s : List ℕ) (D : ℕ) : Prop :=
  -(D : ℝ) ≤ (-1 : ℝ)^s.length * weighted c 0 (histogram s D)

set_option maxRecDepth 10000 in
theorem table_one : histogram [1] 3 = [2,1] := by decide

set_option maxRecDepth 10000 in
theorem table_two : histogram [1,2,5,10] 30 = [2,16,12,0,0] := by decide

set_option maxRecDepth 10000 in
theorem table_three : histogram [1,3,5,10] 90 = [8,54,18,10,0] := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem table_four : histogram [1,2,6,7,8] 504 = [98,62,254,90,0,0] := by decide

theorem coefficient_ceiling (c : ℕ → ℝ) (h₁ : test c [1] 3)
    (h₂ : test c [1,2,5,10] 30) (h₃ : test c [1,3,5,10] 90)
    (h₄ : test c [1,2,6,7,8] 504) : c 0 ≤ 199/69 := by
  unfold test at *
  rw [table_one] at h₁
  rw [table_two] at h₂
  rw [table_three] at h₃
  rw [table_four] at h₄
  norm_num [weighted] at h₁ h₂ h₃ h₄
  linarith

theorem bound_above_quarter (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 199/69) :
    (1:ℝ)/4 < 69/268 ∧ 69/268 ≤ 1/(1+x) := by
  constructor
  · norm_num
  · apply (le_div_iff₀ (by linarith)).2
    linarith

end SumCircle

#print axioms SumCircle.coefficient_ceiling
#print axioms SumCircle.bound_above_quarter
