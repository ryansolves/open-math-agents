import DisjointUnionDegrees

/-! Degree accounting for a hypothetical 59-triple family on twelve vertices.
The inputs are vertex-deletion certificates and the row counts of the
ordinary link graph at a highest-degree vertex. -/

namespace DisjointUnionTwelve
open Finset

/-- If every vertex has degree at least m, the other eleven use at least 11m. -/
theorem largest_le (d : Fin 12 → ℕ) (x : Fin 12) (m : ℕ)
    (sum : ∑ v, d v = 177) (low : ∀ v, m ≤ d v) : d x + 11*m ≤ 177 := by
  have hx : x ∈ (univ : Finset (Fin 12)) := mem_univ _
  have h := sum_le_sum (s := univ.erase x) (f := fun _ : Fin 12 => m)
    (g := d) (fun v _ => low v)
  have add := sum_erase_add (univ : Finset (Fin 12)) d hx
  have size : (univ.erase x).card = 11 := by simp [card_erase_of_mem hx]
  simp only [sum_const, size, smul_eq_mul] at h
  omega

/-- Of the eleven noncentral vertices, at least D-34 have degree exactly 12. -/
theorem low_count (d : Fin 12 → ℕ) (x : Fin 12)
    (sum : ∑ v, d v = 177) (low : ∀ v, 12 ≤ d v) :
    d x ≤ 34 + ((univ.erase x).filter (fun v => d v = 12)).card := by
  let S := (univ : Finset (Fin 12)).erase x
  let L := S.filter (fun v => d v = 12)
  have hx : x ∈ (univ : Finset (Fin 12)) := mem_univ _
  have size : S.card = 11 := by simp [S, card_erase_of_mem hx]
  have point (v : Fin 12) : 13 ≤ d v + (if d v = 12 then 1 else 0) := by
    split <;> have := low v <;> omega
  have h := sum_le_sum (s := S) (fun v _ => point v)
  rw [sum_add_distrib] at h
  have cnt : (∑ v ∈ S, (if d v = 12 then 1 else 0)) = L.card := by
    simp only [L, card_filter]
  rw [cnt] at h
  simp only [sum_const, size, smul_eq_mul] at h
  have add : ∑ v ∈ S, d v + d x = 177 := (sum_erase_add _ d hx).trans sum
  change d x ≤ 34 + L.card
  omega

/-- No high-center degree can meet the missing-pair budget. -/
theorem no_high (D l : ℕ) (lo : 38 ≤ D) (hi : D ≤ 45) (count : D ≤ 34+l)
    (budget : l*(48-D) ≤ 2*(55-D)) : False := by
  interval_cases D <;> omega

/-- Arithmetic certificate after counting incidences and applying the three
eleven-vertex degree-capped bounds. The rows of miss count missing link
edges at each noncentral vertex; each missing edge appears in two rows. -/
theorem no_profile (d miss : Fin 12 → ℕ) (x : Fin 12)
    (sum : ∑ v, d v = 177) (low : ∀ v, 12 ≤ d v)
    (small34 : d x ≤ 34 → ∀ v, 14 ≤ d v)
    (small23 : d x ≤ 23 → ∀ v, 15 ≤ d v)
    (residual : ∀ v, v ≠ x → d v = 12 → 35 ≤ d x →
      38 ≤ d x ∧ 48-d x ≤ miss v)
    (total : ∑ v ∈ univ.erase x, miss v = 2*(55-d x)) : False := by
  by_cases small : d x ≤ 34
  · have bound := largest_le d x 14 sum (small34 small)
    have h23 : d x ≤ 23 := by omega
    have impossible := sum_le_sum (s := (univ : Finset (Fin 12)))
      (fun v _ => small23 h23 v)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum] at impossible
    omega
  · let S := (univ : Finset (Fin 12)).erase x
    let L := S.filter (fun v => d v = 12)
    have big : 35 ≤ d x := by omega
    have count : d x ≤ 34 + L.card := low_count d x sum low
    have bound := largest_le d x 12 sum low
    have pos : 0 < L.card := by omega
    obtain ⟨w, hw⟩ := card_pos.mp pos
    have lowInfo {v} (hv : v ∈ L) := residual v
      (mem_erase.mp (mem_filter.mp hv).1).1 (mem_filter.mp hv).2 big
    have each := sum_le_sum (s := L) (fun v hv => (lowInfo hv).2)
    simp only [sum_const, smul_eq_mul] at each
    have sub : ∑ v ∈ L, miss v ≤ ∑ v ∈ S, miss v :=
      sum_le_sum_of_subset (filter_subset _ _)
    exact no_high (d x) L.card (lowInfo hw).1 (by omega) count
      (each.trans (sub.trans_eq total))

#print axioms no_profile

open DisjointUnionLinks
abbrev Family := Finset (Finset (Fin 12))

private theorem deleted_size (H : Family) (v : Fin 12) :
    degree v H + (outside v H).card = H.card :=
  card_filter_add_card_filter_not (s := H) (fun e => v ∈ e)

private theorem degree_delete_le (H : Family) (v y : Fin 12) :
    degree v (outside y H) ≤ degree v H := by
  apply card_le_card
  intro e he
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩

private theorem two_degree_bound (d : Fin 12 → ℕ) (x w : Fin 12) (hw : w ≠ x)
    (sum : ∑ v, d v = 177) (low : ∀ v, 12 ≤ d v) : d x + d w ≤ 57 := by
  let S := (univ : Finset (Fin 12)).erase x
  have hx : x ∈ (univ : Finset (Fin 12)) := mem_univ _
  have hwS : w ∈ S := mem_erase.mpr ⟨hw,mem_univ _⟩
  have cS : S.card = 11 := by simp [S,card_erase_of_mem hx]
  have c : (S.erase w).card = 10 := by rw [card_erase_of_mem hwS,cS]
  have h := sum_le_sum (s := S.erase w) (fun v _ => low v)
  simp only [sum_const,c,smul_eq_mul] at h
  have h1 : ∑ v ∈ S, d v + d x = 177 := (sum_erase_add _ d hx).trans sum
  have h2 := sum_erase_add S d hwS
  omega

/-- Once the four finite deletion bounds have been certified, Lean verifies
the entire remaining argument on the actual family of triples. -/
theorem exclude_fifty_nine (H : Family) (uniform : ∀ e ∈ H, e.card = 3)
    (size : H.card = 59)
    (bound47 : ∀ y, (outside y H).card ≤ 47)
    (cap37 : ∀ y, (∀ v, degree v (outside y H) ≤ 37) → (outside y H).card ≤ 46)
    (cap34 : ∀ y, (∀ v, degree v (outside y H) ≤ 34) → (outside y H).card ≤ 45)
    (cap23 : ∀ y, (∀ v, degree v (outside y H) ≤ 23) → (outside y H).card ≤ 44) : False := by
  classical
  let d := fun v => degree v H
  obtain ⟨x,hx,maximal⟩ := exists_max_image (univ : Finset (Fin 12)) d univ_nonempty
  have sum : ∑ v, d v = 177 := by rw [sum_degrees 3 H uniform,size]
  have low (v) : 12 ≤ d v := by
    have a := deleted_size H v
    have b := bound47 v
    change 12 ≤ degree v H
    omega
  let star := H.filter (fun e => x ∈ e)
  let co := fun v => degree v star
  have starSize : star.card = d x := rfl
  have all (v) : degree v H ≤ d x := maximal v (mem_univ _)
  have co_le {v} (hv : v ≠ x) : co v ≤ 10 := by
    let p : Finset (Fin 12) := {v,x}
    have pc : p.card = 2 := by simp [p,hv]
    have sub : (star.filter (fun e => v ∈ e)) ⊆
        (univ.powersetCard 3).filter (fun e => p ⊆ e) := by
      intro e he
      obtain ⟨hs,ev⟩ := mem_filter.mp he
      obtain ⟨hh,ex⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,uniform e hh⟩,?_⟩
      intro z hz
      have cases : z = v ∨ z = x := by simpa [p] using hz
      rcases cases with rfl | rfl
      · exact ev
      · exact ex
    have cnt := card_filter_powersetCard_subset p univ 3 (subset_univ _) (by omega)
    have bound := card_le_card sub
    rw [cnt,pc] at bound
    exact bound
  let miss := fun v => 10-co v
  apply no_profile d miss x sum low
  · intro h v
    have B := cap34 v (fun w => (degree_delete_le H w v).trans ((all w).trans h))
    have A := deleted_size H v
    change 14 ≤ degree v H
    omega
  · intro h v
    have B := cap23 v (fun w => (degree_delete_le H w v).trans ((all w).trans h))
    have A := deleted_size H v
    change 15 ≤ degree v H
    omega
  · intro v hv dl big
    have del := deleted_size H v
    change degree v H = 12 at dl
    have notAll : ¬ ∀ w, degree w (outside v H) ≤ 37 := by
      intro h
      have := cap37 v h
      omega
    push Not at notAll
    obtain ⟨w,hw⟩ := notAll
    have wx : w = x := by
      by_contra ne
      have pair := two_degree_bound d x w ne sum low
      have hwd : degree w (outside v H) ≤ d w := degree_delete_le H w v
      omega
    subst w
    have same : (star.filter (fun e => v ∉ e)) = (outside v H).filter (fun e => x ∈ e) := by
      ext e
      simp only [star,outside,mem_filter]
      tauto
    have split := card_filter_add_card_filter_not (s := star) (fun e => v ∈ e)
    rw [same,starSize] at split
    change co v + degree x (outside v H) = d x at split
    change 38 ≤ d x ∧ 48-d x ≤ 10-co v
    omega
  · have hxco : co x = d x := by
      have eq : star.filter (fun e => x ∈ e) = star := filter_eq_self.mpr (fun e he => (mem_filter.mp he).2)
      change (star.filter _).card = d x
      rw [eq,starSize]
    have sumco : ∑ v, co v = 3*d x := sum_degrees 3 star (fun e he => uniform e (mem_filter.mp he).1)
    have h := sum_erase_add (univ : Finset (Fin 12)) co hx
    rw [sumco,hxco] at h
    have tot := sum_congr (s₁ := univ.erase x) rfl (fun v hv =>
      Nat.sub_add_cancel (co_le (mem_erase.mp hv).1))
    have c : (univ.erase x).card = 11 := by simp [card_erase_of_mem hx]
    rw [sum_add_distrib] at tot
    simp only [sum_const,c,smul_eq_mul] at tot
    change (∑ v ∈ univ.erase x, (10-co v)) = 2*(55-d x)
    omega

#print axioms exclude_fifty_nine
end DisjointUnionTwelve
