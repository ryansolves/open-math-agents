import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

/-! A repeated disjoint union of triples cannot straddle linearly intersecting blocks. -/

namespace ShadowBlockGluing
open Finset
variable {V I : Type*} [DecidableEq V] [DecidableEq I]

private theorem shares {A C D U W Z : Finset V}
    (size : A.card = 3) (cov : A ⊆ C ∪ D)
    (a : A ⊆ U) (c : C ⊆ W) (d : D ⊆ Z)
    (w : (U ∩ W).card ≤ 1) (z : (U ∩ Z).card ≤ 1) : False := by
  have ac : A ∩ C ⊆ U ∩ W := inter_subset_inter a c
  have ad : A ∩ D ⊆ U ∩ Z := inter_subset_inter a d
  have cover : A ⊆ (A ∩ C) ∪ (A ∩ D) := by
    intro x hx
    rcases mem_union.mp (cov hx) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx,h⟩)
  have h := (card_le_card cover).trans (card_union_le _ _)
  have h1 := (card_le_card ac).trans w
  have h2 := (card_le_card ad).trans z
  omega

private theorem crossed {A B C D U W : Finset V}
    (size : A.card = C.card) (ne : A ≠ C) (same : A ∪ B = C ∪ D)
    (a : A ⊆ U) (c : C ⊆ U) (b : B ⊆ W) (d : D ⊆ W)
    (linear : (U ∩ W).card ≤ 1) : False := by
  have left : ¬ A ⊆ C := fun h => ne (eq_of_subset_of_card_le h size.ge)
  have right : ¬ C ⊆ A := fun h => ne (eq_of_subset_of_card_le h size.le).symm
  obtain ⟨x,hx,hxc⟩ := not_subset.mp left
  obtain ⟨y,hy,hya⟩ := not_subset.mp right
  have xd : x ∈ D := (mem_union.mp (same ▸ mem_union_left B hx)).resolve_left hxc
  have yb : y ∈ B := (mem_union.mp (same.symm ▸ mem_union_left D hy)).resolve_left hya
  have eq := card_le_one.mp linear x (mem_inter.mpr ⟨a hx,d xd⟩)
    y (mem_inter.mpr ⟨c hy,b yb⟩)
  exact hya (eq ▸ hx)

theorem union_avoids (ids : Finset I) (block : I → Finset V) (edges : I → Finset (Finset V))
    (linear : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → (block i ∩ block j).card ≤ 1)
    (inside : ∀ i ∈ ids, ∀ e ∈ edges i, e ⊆ block i)
    (uniform : ∀ i ∈ ids, ∀ e ∈ edges i, e.card = 3)
    (avoids : ∀ i ∈ ids, ¬ (edges i).HasRepeatedDisjointUnion) :
    ¬ (ids.biUnion edges).HasRepeatedDisjointUnion := by
  rintro ⟨A,hA,B,hB,C,hC,D,hD,hab,hcd,eq,nab,ncd,nac,nad,nbc,nbd⟩
  obtain ⟨i,hi,ha⟩ := mem_biUnion.mp hA
  obtain ⟨j,hj,hb⟩ := mem_biUnion.mp hB
  obtain ⟨k,hk,hc⟩ := mem_biUnion.mp hC
  obtain ⟨l,hl,hd⟩ := mem_biUnion.mp hD
  have align {s t u : I} {a b c : Finset V} (hs : s ∈ ids) (ht : t ∈ ids) (hu : u ∈ ids)
      (ha : a ∈ edges s) (hb : b ∈ edges t) (hc : c ∈ edges u) (cov : a ⊆ b ∪ c) :
      s = t ∨ s = u := by
    by_contra! h
    exact shares (uniform s hs a ha) cov (inside s hs a ha) (inside t ht b hb) (inside u hu c hc)
      (linear s hs t ht h.1) (linear s hs u hu h.2)
  have ai := align hi hk hl ha hc hd (eq ▸ subset_union_left (s₁:=A) (s₂:=B))
  have bj := align hj hk hl hb hc hd (eq ▸ subset_union_right (s₁:=A) (s₂:=B))
  have ck := align hk hi hj hc ha hb (eq.symm ▸ subset_union_left (s₁:=C) (s₂:=D))
  have dl := align hl hi hj hd ha hb (eq.symm ▸ subset_union_right (s₁:=C) (s₂:=D))
  have ij : i = j := by
    by_contra hij
    rcases ai with ik | il <;> rcases bj with jk | jl
    · exact hij (ik.trans jk.symm)
    · subst k; subst l
      exact crossed ((uniform i hi A ha).trans (uniform i hi C hc).symm) nac eq
        (inside i hi A ha) (inside i hi C hc) (inside j hj B hb) (inside j hj D hd) (linear i hi j hj hij)
    · subst l; subst k
      exact crossed ((uniform i hi A ha).trans (uniform i hi D hd).symm) nad (eq.trans (union_comm C D))
        (inside i hi A ha) (inside i hi D hd) (inside j hj B hb) (inside j hj C hc) (linear i hi j hj hij)
    · exact hij (il.trans jl.symm)
  subst j
  have ki : k=i := ck.elim id id
  have li : l=i := dl.elim id id
  subst k; subst l
  exact avoids i hi ⟨A,ha,B,hb,C,hc,D,hd,hab,hcd,eq,nab,ncd,nac,nad,nbc,nbd⟩

#print axioms union_avoids
end ShadowBlockGluing
