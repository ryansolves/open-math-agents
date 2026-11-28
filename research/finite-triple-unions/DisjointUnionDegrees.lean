import DisjointUnionLinks

/-! Degree counting and the deletion interval used by the exact finite search. -/

namespace DisjointUnionLinks
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

def degree (v : V) (H : Finset (Finset V)) := (H.filter (fun e => v∈e)).card

theorem sum_degrees (r : ℕ) (H : Finset (Finset V)) (uniform : ∀ e∈H, e.card=r) :
    ∑ v, degree v H = r*H.card := by
  classical
  unfold degree
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ e∈H,e.card := by
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.card_filter]
      simp
    _ = _ := by simpa [Nat.mul_comm] using Finset.sum_congr rfl (fun e he => uniform e he)

theorem deletion_interval (r B : ℕ) (H : Finset (Finset V)) (uniform : ∀ e∈H, e.card=r)
    (previous : ∀ v, (outside v H).card ≤ B) :
    ∃ v : V, H.card ≤ B + degree v H ∧ Fintype.card V * degree v H ≤ r*H.card := by
  classical
  obtain ⟨v,_,minimal⟩ := Finset.exists_min_image (univ : Finset V) (fun x => degree x H) univ_nonempty
  refine ⟨v,?_,?_⟩
  · have part := Finset.card_filter_add_card_filter_not (s:=H) (fun e => v∈e)
    have bound := previous v
    unfold degree outside at *
    omega
  · have bound := Finset.sum_le_sum (fun x (hx : x ∈ (univ : Finset V)) => minimal x hx)
    simpa [sum_degrees r H uniform] using bound

#print axioms deletion_interval
end DisjointUnionLinks
