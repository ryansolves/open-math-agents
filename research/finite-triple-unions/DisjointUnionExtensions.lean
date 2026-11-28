import DisjointUnionDegrees

namespace DisjointUnionLinks
open Finset

theorem deletion_average {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (r B : ℕ) (H : Finset (Finset V)) (uniform : ∀ e ∈ H, e.card = r)
    (bound : ∀ v, (outside v H).card ≤ B) :
    Fintype.card V * H.card ≤ Fintype.card V * B + r * H.card := by
  obtain ⟨v, count, low⟩ := deletion_interval r B H uniform bound
  calc
    _ ≤ Fintype.card V * (B + degree v H) := Nat.mul_le_mul_left _ count
    _ = Fintype.card V * B + Fintype.card V * degree v H := Nat.mul_add _ _ _
    _ ≤ _ := Nat.add_le_add_left low _

/-- Separates the two finite computational inputs from the averaging argument. -/
theorem twelve_vertex_bound (H : Finset (Finset (Fin 12)))
    (uniform : ∀ e ∈ H, e.card = 3)
    (previous : ∀ v, (outside v H).card ≤ 48)
    (saturated : ∀ v, (outside v H).card = 48 → H.card ≤ 58) :
    H.card ≤ 62 := by
  by_cases exactSize : ∃ v, (outside v H).card = 48
  · obtain ⟨v, hv⟩ := exactSize
    exact (saturated v hv).trans (by decide)
  · have bound (v : Fin 12) : (outside v H).card ≤ 47 := by
      have h := previous v
      have ne : (outside v H).card ≠ 48 := fun he => exactSize ⟨v, he⟩
      omega
    have h := deletion_average 3 47 H uniform bound
    simp only [Fintype.card_fin] at h
    omega

#print axioms deletion_average
#print axioms twelve_vertex_bound
end DisjointUnionLinks
