import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

/-! Exact deletion and link criterion for families in Erdős problem 643. -/

namespace DisjointUnionLinks
open Finset
variable {V : Type*} [DecidableEq V]

def outside (v : V) (H : Finset (Finset V)) := H.filter (fun e => v ∉ e)

/-- Two partitions containing v, each oriented with its incident edge first. -/
def Compatible (v : V) (H : Finset (Finset V)) : Prop :=
  ∀ A∈H, ∀ B∈H, ∀ C∈H, ∀ D∈H,
    v∈A → v∉B → v∈C → v∉D →
    Disjoint A B → Disjoint C D → A∪B=C∪D → B=D

private theorem cancel_partition {A B D : Finset V}
    (ab : Disjoint A B) (ad : Disjoint A D) (eq : A∪B=A∪D) : B=D := by
  ext x
  have same : x∈A∪B ↔ x∈A∪D := eq ▸ Iff.rfl
  simp only [mem_union] at same
  have h1 : x∈A → x∉B := fun hx => disjoint_left.mp ab hx
  have h2 : x∈A → x∉D := fun hx => disjoint_left.mp ad hx
  tauto

theorem deletion_criterion (v : V) (H : Finset (Finset V)) :
    ¬H.HasRepeatedDisjointUnion ↔
    ¬(outside v H).HasRepeatedDisjointUnion ∧ Compatible v H := by
  constructor
  · intro good
    constructor
    · rintro ⟨A,ha,B,hb,C,hc,D,hd,rest⟩
      exact good ⟨A,(mem_filter.mp ha).1,B,(mem_filter.mp hb).1,C,(mem_filter.mp hc).1,
        D,(mem_filter.mp hd).1,rest⟩
    · intro A ha B hb C hc D hd va vb vc vd ab cd eq
      by_contra bd
      have ac : A≠C := by
        rintro rfl
        exact bd (cancel_partition ab cd eq)
      exact good ⟨A,ha,B,hb,C,hc,D,hd,ab,cd,eq,
        fun h => vb (h ▸ va), fun h => vd (h ▸ vc), ac, fun h => vd (h ▸ va),
        fun h => vb (h ▸ vc),bd⟩
  · rintro ⟨out,ok⟩ ⟨A,ha,B,hb,C,hc,D,hd,ab,cd,eq,nab,ncd,nac,nad,nbc,nbd⟩
    have mem : (v∈A ∨ v∈B) ↔ (v∈C ∨ v∈D) := by
      simpa only [mem_union] using (show v∈A∪B ↔ v∈C∪D from eq ▸ Iff.rfl)
    by_cases va : v∈A
    · have vb := disjoint_left.mp ab va
      rcases mem.mp (.inl va) with vc | vd
      · exact nbd (ok A ha B hb C hc D hd va vb vc (disjoint_left.mp cd vc) ab cd eq)
      · exact nbc (ok A ha B hb D hd C hc va vb vd (disjoint_left.mp cd.symm vd) ab cd.symm (by simpa [union_comm] using eq))
    · by_cases vb : v∈B
      · rcases mem.mp (.inr vb) with vc | vd
        · exact nad (ok B hb A ha C hc D hd vb va vc (disjoint_left.mp cd vc) ab.symm cd (by simpa [union_comm] using eq))
        · exact nac (ok B hb A ha D hd C hc vb va vd (disjoint_left.mp cd.symm vd) ab.symm cd.symm (by simpa [union_comm] using eq))
      · have vc : v∉C := fun h => (mem.mpr (.inl h)).elim va vb
        have vd : v∉D := fun h => (mem.mpr (.inr h)).elim va vb
        exact out ⟨A,mem_filter.mpr ⟨ha,va⟩,B,mem_filter.mpr ⟨hb,vb⟩,
          C,mem_filter.mpr ⟨hc,vc⟩,D,mem_filter.mpr ⟨hd,vd⟩,ab,cd,eq,nab,ncd,nac,nad,nbc,nbd⟩

#print axioms deletion_criterion
end DisjointUnionLinks
