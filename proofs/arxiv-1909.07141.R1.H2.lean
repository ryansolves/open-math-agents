import OMAReductions.R_arxiv_1909_07141_R1

-- Credit: @ryansolves
namespace FairSampling
open Set

/-- A bijection identifies the occurrences of color i in a sorted prefix with
the individual ranks of that color whose sorted positions fall in the prefix. -/
theorem count_by_rank {n N L : ℕ} (e : Fin L ≃ Fin n × Fin N) (i : Fin n) (j : ℕ) :
    (Finset.univ.filter fun h : Fin L => h.val < j ∧ (e h).1 = i).card =
    (Finset.univ.filter fun r : Fin N => (e.symm (i,r)).val < j).card := by
  apply Finset.card_nbij' (fun h => (e h).2) (fun r => e.symm (i,r))
  · intro h hh
    obtain ⟨_, hlt, he⟩ := Finset.mem_filter.mp hh
    simpa [← he] using hlt
  · intro r hr
    simpa using hr
  · intro h hh
    obtain ⟨_, _, he⟩ := Finset.mem_filter.mp hh
    simp [← he]
  · intro r _
    simp

/-- Between adjacent marks put a cut at the previous mark, with the endpoints fixed.
This remains an ordered mesh when consecutive marks coincide. -/
theorem mesh {L : ℕ} (hL : 0 < L) (x : Fin L → Icc (0:ℝ) 1) (mono : Monotone x) :
    ∃ p : Fin (L+1) → Icc (0:ℝ) 1, Monotone p ∧ (p 0 : ℝ) = 0 ∧
      (p (Fin.last L) : ℝ) = 1 ∧
      (∀ (h : Fin L) (j : Fin (L+1)), h.val < j.val → x h ≤ p j) ∧
      (∀ (h : Fin L) (j : Fin (L+1)), j.val ≤ h.val → p j ≤ x h) := by
  let p (j : Fin (L+1)) : Icc (0:ℝ) 1 :=
    if j.val = 0 then 0 else if e : j.val = L then 1 else x ⟨j.val-1, by omega⟩
  have before (h : Fin L) (j : Fin (L+1)) (hj : h.val < j.val) : x h ≤ p j := by
    dsimp only [p]
    split_ifs with z last
    · omega
    · exact (x h).2.2
    · apply mono
      change h.val ≤ j.val-1
      omega
  have after (h : Fin L) (j : Fin (L+1)) (hj : j.val ≤ h.val) : p j ≤ x h := by
    dsimp only [p]
    split_ifs with z last
    · exact (x h).2.1
    · omega
    · apply mono
      change j.val-1 ≤ h.val
      omega
  refine ⟨p, ?_, by simp [p], by simp [p, Nat.ne_of_gt hL], before, after⟩
  intro a b hab
  rcases eq_or_lt_of_le hab with eq | lt
  · rw [eq]
  · have v : a.val < b.val := lt
    let h : Fin L := ⟨a.val, by omega⟩
    exact (after h a le_rfl).trans (before h b v)

/-- An ordered enumeration of the equal-value marks yields a word whose prefix
counts approximate all the scaled cumulative values by at most one. -/
theorem sample_from_marks {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (F : Fin n → Icc (0:ℝ) 1 → ℝ) (monoF : ∀ i, Monotone (F i))
    (lo : ∀ i x, 0 ≤ F i x) (hi : ∀ i x, F i x ≤ N)
    (marks : Fin n × Fin N → Icc (0:ℝ) 1)
    (value : ∀ (i : Fin n) (r : Fin N), F i (marks (i,r)) = (r.val:ℝ)+1) :
    ∃ (L : ℕ) (w : Fin L → Fin n) (p : Fin (L+1) → Icc (0:ℝ) 1),
    (∀ i, (Finset.univ.filter fun h : Fin L => h.val < (Fin.last L).val ∧ w h = i).card = N) ∧
    Monotone p ∧ (p 0 : ℝ) = 0 ∧ (p (Fin.last L) : ℝ) = 1 ∧
    ∀ (i : Fin n) (j : Fin (L+1)),
      let b := (Finset.univ.filter fun h : Fin L => h.val < j.val ∧ w h = i).card
      (b:ℝ) ≤ F i (p j) ∧ F i (p j) ≤ b + 1 := by
  classical
  let L := n*N
  let original : Fin L ≃ Fin n × Fin N := finProdFinEquiv.symm
  let e := (Tuple.sort (marks ∘ original)).trans original
  have sorted : Monotone (marks ∘ e) := Tuple.monotone_sort (marks ∘ original)
  obtain ⟨p,ordered,p0,p1,before,after⟩ := mesh (Nat.mul_pos hn hN) _ sorted
  refine ⟨L,fun h => (e h).1,p,?_,ordered,p0,p1,?_⟩
  · intro i
    rw [count_by_rank]
    simp [Fin.isLt]
  intro i j
  let pos (r : Fin N) := (e.symm (i,r)).val
  have inc : Monotone pos := by
    apply StrictMono.monotone
    intro r s hrs
    by_contra! opposite
    have w := sorted (show e.symm (i,s) ≤ e.symm (i,r) from opposite)
    have v := monoF i w
    simp only [Function.comp_apply, Equiv.apply_symm_apply, value] at v
    have rs : (r.val:ℝ) < s.val := by exact_mod_cast hrs
    linarith
  let b := (Finset.univ.filter fun r => pos r < j.val).card
  have cardN : b ≤ N := (Finset.card_filter_le _ _).trans_eq (by simp)
  have which (r : Fin N) : r.val < b ↔ pos r < j.val :=
    Tuple.lt_card_lt_iff_apply_lt_of_monotone inc
  dsimp only
  rw [count_by_rank]
  change (b:ℝ) ≤ F i (p j) ∧ F i (p j) ≤ (b:ℝ)+1
  constructor
  · by_cases z : b = 0
    · simpa [z] using lo i (p j)
    let r : Fin N := ⟨b-1,by omega⟩
    have w := before (e.symm (i,r)) j ((which r).mp (by dsimp [r]; omega))
    have v := monoF i w
    simp only [Function.comp_apply, Equiv.apply_symm_apply, value] at v
    have eq : r.val + 1 = b := by dsimp [r]; omega
    simpa only [← eq, Nat.cast_add, Nat.cast_one] using v
  · by_cases last : b = N
    · rw [last]
      linarith [hi i (p j)]
    let r : Fin N := ⟨b,by omega⟩
    have excluded : j.val ≤ pos r := le_of_not_gt (fun h => (lt_irrefl b) ((which r).mpr h))
    have w := after (e.symm (i,r)) j excluded
    have v := monoF i w
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, value, r] using v
open MeasureTheory Set OMA.R_arxiv_1909_07141_R1

theorem cdf_endpoints (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (support : μ (Icc 0 1) = 1) : μ.real (Iic 0) = 0 ∧ μ.real (Iic 1) = 1 := by
  have outside : μ (Icc (0:ℝ) 1)ᶜ = 0 := by
    rw [measure_compl measurableSet_Icc (measure_ne_top _ _),measure_univ,support,tsub_self]
  have low : Iic (0:ℝ) ∩ Icc 0 1 = {0} := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Icc,mem_singleton_iff]
    constructor
    · intro ⟨a,b,_⟩
      exact le_antisymm a b
    · rintro rfl
      exact ⟨le_rfl,le_rfl,zero_le_one⟩
  have high : Iic (1:ℝ) ∩ Icc 0 1 = Icc 0 1 := inter_eq_right.mpr (fun _ h => h.2)
  constructor
  · change (μ (Iic 0)).toReal = 0
    rw [← measure_inter_conull (s := Iic 0) outside, low, measure_singleton, ENNReal.toReal_zero]
  · change (μ (Iic 1)).toReal = 1
    rw [← measure_inter_conull (s := Iic 1) outside, high, support, ENNReal.toReal_one]

/-- Sorting the individual players' equal-value marks gives a single common
sampling mesh, with one bead of uncertainty at a prefix even in the presence of ties. -/
theorem quantile_sampling : H2 := by
  intro n hn μ prob atoms support N pos
  let F (i : Fin n) (x : ℝ) := (N:ℝ) * (μ i).real (Iic x)
  have increasing (i : Fin n) : Monotone (F i) := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
    exact measureReal_mono (Iic_subset_Iic.mpr hab) (@measure_ne_top _ _ (μ i) _ _)
  have endpts (i : Fin n) : F i 0 = 0 ∧ F i 1 = N := by
    obtain ⟨lo,hi⟩ := @cdf_endpoints (μ i) (prob i) (atoms i) (support i)
    simp [F,lo,hi]
  have exists_mark (i : Fin n) (r : Fin N) :
      ∃ x : Icc (0:ℝ) 1, F i x = (r.val:ℝ)+1 := by
    have cont : Continuous (F i) := continuous_const.mul
      (@continuous_cumulative (μ i) (prob i) (atoms i))
    have range : (r.val:ℝ)+1 ∈ Icc (F i 0) (F i 1) := by
      rw [(endpts i).1,(endpts i).2]
      constructor
      · positivity
      · exact_mod_cast r.isLt
    obtain ⟨x,hx,eq⟩ := intermediate_value_Icc (zero_le_one' ℝ) cont.continuousOn range
    exact ⟨⟨x,hx⟩,eq⟩
  choose x hx using exists_mark
  apply sample_from_marks (by omega : 0 < n) pos (fun i x => F i x)
    (fun i _ _ h => increasing i h) _ _ (fun t => x t.1 t.2) hx
  · intro i x
    exact (endpts i).1.ge.trans (increasing i x.2.1)
  · intro i x
    exact (increasing i x.2.2).trans (endpts i).2.le

end FairSampling

theorem OMA.solution : OMA.R_arxiv_1909_07141_R1.H2 := FairSampling.quantile_sampling
