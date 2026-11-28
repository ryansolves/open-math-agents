import FiveChainCertificate

namespace SingleThreeCore
open Finset

theorem product_le_geometric_tail {α : Type*} (s : Finset α) (w : α → ℚ)
    (hn : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i < 1) :
    (∏ i ∈ s, (1+w i)) ≤ 1/(1-∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha] at hs
    have wa : 0 ≤ w a := hn a (mem_insert_self _ _)
    have nn : ∀ i ∈ s, 0 ≤ w i := fun i hi => hn i (mem_insert_of_mem hi)
    have sn : 0 ≤ ∑ i ∈ s, w i := sum_nonneg nn
    have sc : ∑ i ∈ s, w i < 1 := by linarith
    have bound := ih nn sc
    rw [prod_insert ha,sum_insert ha]
    calc (1+w a)*(∏ i ∈ s, (1+w i)) ≤ (1+w a)*(1/(1-∑ i ∈ s, w i)) :=
          mul_le_mul_of_nonneg_left bound (by linarith)
         _ ≤ 1/(1-(w a+∑ i ∈ s, w i)) := by
          rw [mul_one_div]
          apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
          nlinarith [mul_nonneg wa sn, sq_nonneg (w a)]

private theorem sum_identity (q C : ℚ) (hc : 1+C*q=C) (n : ℕ) :
    (∑ i ∈ range n, q^i)+C*q^n=C := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    linear_combination ih + q^n*hc

theorem rectangular_bound (U V m n : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range n, 4*(1/2:ℚ)^(U+i)*(1/3:ℚ)^(V+j)) ≤
        12*(1/2:ℚ)^U*(1/3:ℚ)^V := by
  have a := sum_identity (1/2) 2 (by norm_num) m
  have b := sum_identity (1/3) (3/2) (by norm_num) n
  have a' : (∑ i ∈ range m, (1/2:ℚ)^i) ≤ 2 := by linarith [show 0 ≤ (1/2:ℚ)^m by positivity]
  have b' : (∑ j ∈ range n, (1/3:ℚ)^j) ≤ 3/2 := by linarith [show 0 ≤ (1/3:ℚ)^n by positivity]
  have eq : (∑ i ∈ range m, ∑ j ∈ range n, 4*(1/2:ℚ)^(U+i)*(1/3:ℚ)^(V+j)) =
      (4*(1/2:ℚ)^U*(1/3:ℚ)^V)*
      ((∑ i ∈ range m,(1/2:ℚ)^i)*(∑ j ∈ range n,(1/3:ℚ)^j)) := by
    simp only [Finset.mul_sum, Finset.sum_mul, pow_add]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    ring
  rw [eq]
  have sm := mul_le_mul a' b' (by positivity) (by norm_num)
  calc _ ≤ 4*(1/2:ℚ)^U*(1/3:ℚ)^V*(2*(3/2)) :=
          mul_le_mul_of_nonneg_left sm (by positivity)
       _ = _ := by ring

theorem outside_rectangles (m n : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range n, 4*(1/2:ℚ)^(17+i)*(1/3:ℚ)^(0+j)) +
    (∑ i ∈ range m, ∑ j ∈ range n, 4*(1/2:ℚ)^(1+i)*(1/3:ℚ)^(11+j)) ≤ tailSum := by
  have h := add_le_add (rectangular_bound 17 0 m n) (rectangular_bound 1 11 m n)
  exact h.trans (by norm_num [tailSum])

#print axioms product_le_geometric_tail
#print axioms outside_rectangles
end SingleThreeCore
