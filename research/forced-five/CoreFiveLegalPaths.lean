import FiveChainCertificate

namespace SingleThreeCore

def legal (r : ℕ) : List ℕ → Prop
  | [] => True
  | s :: tail => (∃ k : ℕ, 2 ≤ k ∧ k%2=0 ∧ ¬ 5 ∣ k ∧ s+1=k*r) ∧ s.Prime ∧ legal s tail

theorem legal_geometry {r : ℕ} {rest : List ℕ} (hr : 7 ≤ r) (h : legal r rest) :
    pathOK r rest := by
  induction rest generalizing r with
  | nil => trivial
  | cons s tail ih =>
    obtain ⟨⟨k,hk,_,_,hs⟩,_,ht⟩ := h
    have hg : 2*r ≤ s+1 := hs ▸ Nat.mul_le_mul_right r hk
    exact ⟨hg,ih (by omega) ht⟩

theorem trial_accepts_prime {q : ℕ} (hq : q.Prime) : trial q = true := by
  unfold trial
  apply List.all_eq_true.mpr
  intro p hp
  have two : 2 ≤ p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  by_cases h : q=p
  · simp [h]
  · have nd : ¬ p ∣ q := fun hd => h ((Nat.dvd_prime_two_le hq two).mp hd).symm
    simpa [h] using (show q%p ≠ 0 from fun z => nd (Nat.dvd_of_mod_eq_zero z))

private theorem fold_ge_start (xs : List ℚ) (a : ℚ) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih _)

private theorem fold_ge_member (xs : List ℚ) (a x : ℚ) (h : x∈xs) : x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact (le_max_right a x).trans (fold_ge_start _ _)
    · exact ih _ h'

theorem legal_path_bound {r : ℕ} {rest : List ℕ} (hr : 7 ≤ r) (h : legal r rest) (d : ℕ) :
    pathProduct r rest ≤ chainBound d r := by
  induction d generalizing r rest with
  | zero => exact path_cap (by omega) (legal_geometry hr h)
  | succ d ih =>
    let opts := [2,4,6,8,12].map fun k : ℕ =>
      if trial (k*r-1) then chainBound d (k*r-1) else 1
    let start : ℚ := (14*r:ℚ)/(14*r-2)
    have base : start ≤ opts.foldl max start := fold_ge_start _ _
    have hr' : (7:ℚ) ≤ r := by exact_mod_cast hr
    change pathProduct r rest ≤ ((r:ℚ)+1)/r * opts.foldl max start
    cases rest with
    | nil =>
      have one : 1 ≤ start := by
        change 1 ≤ (14*r:ℚ)/(14*r-2)
        apply (le_div_iff₀ (by linarith)).mpr
        linarith
      simp only [pathProduct, List.map_nil, List.prod_nil]
      exact mul_le_mul_of_nonneg_left (one.trans base) (by positivity)
    | cons s tail =>
      obtain ⟨⟨k,hk,even,no5,eq⟩,hs,ht⟩ := h
      have geom : 2*r ≤ s+1 := eq ▸ Nat.mul_le_mul_right r hk
      have hs7 : 7 ≤ s := by omega
      have peel : pathProduct r (s::tail) = ((r:ℚ)+1)/r * pathProduct s tail := by
        simp [pathProduct]
      rw [peel]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases big : 14 ≤ k
      · have bound := path_cap (show 2 ≤ s by omega) (legal_geometry hs7 ht)
        have sm : 14*r ≤ s+1 := eq ▸ Nat.mul_le_mul_right r big
        have hsm : (14:ℚ)*r ≤ s+1 := by exact_mod_cast sm
        have hs' : (7:ℚ) ≤ s := by exact_mod_cast hs7
        apply bound.trans (le_trans _ base)
        dsimp [start]
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        nlinarith
      · have mem : k ∈ ([2,4,6,8,12] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          omega
        have eq' : k*r-1=s := by omega
        have member : chainBound d s ∈ opts := by
          apply List.mem_map.mpr
          exact ⟨k,mem,by simp [eq',trial_accepts_prime hs]⟩
        exact (ih hs7 ht).trans (fold_ge_member _ _ _ member)

#print axioms legal_path_bound
end SingleThreeCore
