import DisjointUnionLinks

/-! All equal-size edges through one vertex, together with a disjoint matching,
give lower witnesses for the distinct-union problem. -/

namespace DisjointUnionLinks
open Finset
variable {V : Type*} [DecidableEq V]

theorem star_and_matching {v : V} {r : ℕ} {H : Finset (Finset V)}
    (positive : 0<r) (uniform : ∀ e∈H, e.card=r)
    (matching : ∀ e∈outside v H, ∀ f∈outside v H, e≠f → Disjoint e f) :
    ¬H.HasRepeatedDisjointUnion := by
  apply (deletion_criterion v H).mpr
  constructor
  · rintro ⟨A,ha,B,hb,C,hc,D,hd,ab,cd,eq,nab,ncd,nac,nad,nbc,nbd⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by rw [uniform A (mem_filter.mp ha).1]; exact positive)
    have mem : x∈C∪D := eq ▸ (mem_union_left B hx)
    rcases mem_union.mp mem with h | h
    · exact disjoint_left.mp (matching A ha C hc nac) hx h
    · exact disjoint_left.mp (matching A ha D hd nad) hx h
  · intro A ha B hb C hc D hd va vb vc vd ab cd eq
    by_contra different
    have bd := matching B (mem_filter.mpr ⟨hb,vb⟩) D (mem_filter.mpr ⟨hd,vd⟩) different
    have sub : B∪D ⊆ A∪B := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · exact mem_union_right _ h
      · rw [eq]; exact mem_union_right _ h
    have strict : B∪D ⊂ A∪B := Finset.ssubset_iff_subset_ne.mpr ⟨sub,by
      intro same
      have yes : v∈B∪D := same ▸ (mem_union_left B va)
      exact (mem_union.mp yes).elim vb vd⟩
    have fewer := Finset.card_lt_card strict
    rw [card_union_of_disjoint bd,card_union_of_disjoint ab, uniform A ha,uniform B hb,uniform D hd] at fewer
    omega

#print axioms star_and_matching
end DisjointUnionLinks
