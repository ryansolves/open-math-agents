import CoreFiveTails
import CoreFiveLegalPaths

namespace SingleThreeCore
open Finset

abbrev Pair := ℕ × ℕ
def box : Finset Pair := range 16 ×ˢ range 11
def rootMass (x : Pair) : ℚ := 4*(1/2:ℚ)^(x.1+1)*(1/3:ℚ)^x.2
def boxWeight (x : Pair) : ℚ :=
  if x ∈ box then rootBound (x.1+1) x.2 else 1+rootMass x

theorem rootBound_one (u v : ℕ) : 1 ≤ rootBound u v := by
  let r : ℕ := 2^u*3^v-1
  change 1 ≤ if 7 ≤ r ∧ trial r then chainBound 3 r else 1
  split
  · rename_i h
    have hr : 7 ≤ r := h.1
    have pos : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
    have one : 1 ≤ ((r:ℚ)+1)/r := (le_div_iff₀ pos).mpr (by linarith)
    apply one.trans
    simpa [pathProduct] using (legal_path_bound (r:=r) (rest:=[]) hr trivial 3)
  · rfl

theorem box_product : (∏ x ∈ box, rootBound (x.1+1) x.2) = smallProduct := by
  rw [box,Finset.prod_product]
  unfold smallProduct
  have li (n : ℕ) (f : ℕ → ℚ) :
      (∏ i ∈ range n, f i) = ((List.range n).map f).prod := by
    have same : (List.range n).toFinset = range n := by ext; simp
    rw [← same]
    exact List.prod_toFinset f List.nodup_range
  simp only [li]

private theorem shifted_sum (S : Finset Pair) (a b N : ℕ)
    (h : ∀ x ∈ S, a ≤ x.1 ∧ b ≤ x.2 ∧ x.1<N ∧ x.2<N) :
    (∑ x ∈ S, rootMass x) ≤
    ∑ i ∈ range N, ∑ j ∈ range N, 4*(1/2:ℚ)^(a+1+i)*(1/3:ℚ)^(b+j) := by
  let f := fun x : Pair => (x.1-a,x.2-b)
  let w := fun x : Pair => 4*(1/2:ℚ)^(a+1+x.1)*(1/3:ℚ)^(b+x.2)
  have sub : S.image f ⊆ range N ×ˢ range N := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_,_,h₁,h₂⟩ := h x hx
    simpa [f] using And.intro (show x.1-a<N by omega) (show x.2-b<N by omega)
  have eq : (∑ y ∈ S.image f, w y) = ∑ x ∈ S, rootMass x := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨h₁,h₂,_,_⟩ := h x hx
      simp only [f,w,rootMass]
      rw [show a+1+(x.1-a)=x.1+1 by omega,show b+(x.2-b)=x.2 by omega]
    · intro x hx y hy e
      obtain ⟨h₁,h₂,_,_⟩ := h x hx
      obtain ⟨h₃,h₄,_,_⟩ := h y hy
      have e₁ := congrArg Prod.fst e
      have e₂ := congrArg Prod.snd e
      dsimp [f] at e₁ e₂
      exact Prod.ext (by omega) (by omega)
  rw [← eq]
  have le := Finset.sum_le_sum_of_subset_of_nonneg sub (f:=w) (fun i _ _ => by dsimp [w]; positivity)
  simpa [Finset.sum_product,w] using le

theorem outside_budget (E : Finset Pair) (h : ∀ x ∈ E, x ∉ box) :
    E.sum rootMass ≤ tailSum := by
  let N:= E.sup (fun x => max x.1 x.2) + 1
  have lt (x : Pair) (hx : x∈E) : x.1<N ∧ x.2<N := by
    have cap := Finset.le_sup (f:=fun y : Pair => max y.1 y.2) hx
    dsimp [N]
    omega
  let S:= E.filter (fun x => 16 ≤ x.1)
  have first := shifted_sum S 16 0 N (by
    intro x hx
    obtain ⟨hx,lo⟩ := Finset.mem_filter.mp hx
    exact ⟨lo,Nat.zero_le _,lt x hx⟩)
  have second := shifted_sum (E \ S) 0 11 N (by
    intro x hx
    obtain ⟨hx,no⟩ := Finset.mem_sdiff.mp hx
    have notbox := h x hx
    have low : x.1<16 := by
      by_contra! hc
      exact no (Finset.mem_filter.mpr ⟨hx,hc⟩)
    have high : 11 ≤ x.2 := by
      by_contra! t
      exact notbox (Finset.mem_product.mpr ⟨Finset.mem_range.mpr low,Finset.mem_range.mpr t⟩)
    exact ⟨Nat.zero_le _,high,lt x hx⟩)
  have add := add_le_add first second
  rw [add_comm (S.sum rootMass) _, Finset.sum_sdiff (show S ⊆ E from Finset.filter_subset ..)] at add
  exact add.trans (outside_rectangles N N)

theorem weight_budget (E : Finset Pair) : E.prod boxWeight ≤ 187/100 := by
  let I := E ∩ box
  let O := E \ I
  have sub : I ⊆ E := Finset.inter_subset_left
  have hi : I.prod boxWeight ≤ smallProduct := by
    rw [← box_product]
    have eq : I.prod boxWeight = ∏ x ∈ I, rootBound (x.1+1) x.2 := by
      apply Finset.prod_congr rfl
      intro x hx
      simp [boxWeight,(Finset.mem_inter.mp hx).2]
    rw [eq]
    exact Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
      (fun x _ => le_trans zero_le_one (rootBound_one _ _)) (fun x _ _ => rootBound_one _ _)
  have out : ∀ x ∈ O, x ∉ box := fun x hx b => (Finset.mem_sdiff.mp hx).2
    (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1,b⟩)
  have budget := outside_budget O out
  have sumSmall : tailSum<1 := by norm_num [tailSum]
  have pos : ∀ x ∈ O, 0 ≤ rootMass x := fun x _ => by unfold rootMass; positivity
  have ho : O.prod boxWeight ≤ 1/(1-tailSum) := by
    have eq : O.prod boxWeight = ∏ x ∈ O, (1+rootMass x) :=
      Finset.prod_congr rfl (fun x hx => by simp [boxWeight,out x hx])
    rw [eq]
    apply (product_le_geometric_tail O rootMass pos (budget.trans_lt sumSmall)).trans
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  have iPos : 0 ≤ I.prod boxWeight := prod_nonneg (fun x hx => by
    simp [boxWeight,(Finset.mem_inter.mp hx).2]
    exact (rootBound_one _ _).trans' zero_le_one)
  rw [← Finset.prod_sdiff sub]
  change O.prod boxWeight * I.prod boxWeight ≤ _
  have combo := mul_le_mul ho hi iPos (div_nonneg zero_le_one (by linarith))
  apply combo.trans
  simpa [div_eq_mul_inv,mul_comm] using certificate.le

end SingleThreeCore
