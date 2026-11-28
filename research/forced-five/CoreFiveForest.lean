import CoreFiveLegalPaths

namespace SingleThreeCore
open Finset

def closed (P : Finset ℕ) : Prop :=
  ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ P, c ∣ p+1 → c ∈ P

def uniqueUse (P : Finset ℕ) : Prop :=
  ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q

theorem edge_multiplier {P : Finset ℕ} (pr : ∀ x ∈ P, x.Prime ∧ 7 ≤ x)
    (cl : closed P) {r s : ℕ} (hr : r ∈ P) (hs : s ∈ P) (hd : r ∣ s+1) :
    ∃ k : ℕ, 2 ≤ k ∧ k%2=0 ∧ ¬ 5 ∣ k ∧ s+1=k*r := by
  obtain ⟨k,eq⟩ := hd
  have hr7 := (pr r hr).2
  have hs7 := (pr s hs).2
  have oddR := (pr r hr).1.odd_of_ne_two (by omega)
  have oddS := (pr s hs).1.odd_of_ne_two (by omega)
  have evenS : 2 ∣ s+1 := by obtain ⟨j,hj⟩ := oddS; omega
  rw [eq] at evenS
  have evenK : 2 ∣ k := (Nat.prime_two.dvd_mul.mp evenS).resolve_left (by
    obtain ⟨j,hj⟩ := oddR
    omega)
  have pos : k ≠ 0 := fun hz => by simp [hz] at eq
  refine ⟨k,by omega,by omega,?_,eq.trans (Nat.mul_comm _ _)⟩
  intro d5
  have g := cl 5 (by decide) (by decide) s hs (eq ▸ dvd_mul_of_dvd_right d5 r)
  have := (pr 5 g).2
  omega

theorem extract_path {P : Finset ℕ} (pr : ∀ x ∈ P, x.Prime ∧ 7 ≤ x)
    (cl : closed P) (un : uniqueUse P) (r : ℕ) (hr : r ∈ P) :
    ∃ xs : List ℕ, legal r xs ∧ (r::xs).Nodup ∧
      (∀ v ∈ r::xs, v ∈ P ∧ r ≤ v) ∧
      (∀ v ∈ r::xs, ∀ q ∈ P, v ∣ q+1 → q ∈ r::xs) := by
  classical
  by_cases child : ∃ s ∈ P, r ∣ s+1
  · obtain ⟨s,hs,div⟩ := child
    obtain ⟨k,hk,hev,hn5,eq⟩ := edge_multiplier pr cl hr hs div
    have hr7 := (pr r hr).2
    have growth : 2*r ≤ s+1 := eq ▸ Nat.mul_le_mul_right r hk
    have rs : r<s := by omega
    obtain ⟨xs,leg,nd,inside,safe⟩ := extract_path pr cl un s hs
    refine ⟨s::xs,⟨⟨k,hk,hev,hn5,eq⟩,(pr s hs).1,leg⟩,?_,?_,?_⟩
    · apply List.nodup_cons.mpr
      exact ⟨fun h => (Nat.not_le_of_gt rs) (inside r h).2,nd⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact ⟨hr,le_rfl⟩
      · exact ⟨(inside v h).1,rs.le.trans (inside v h).2⟩
    · intro v hv q hq dvd
      rcases List.mem_cons.mp hv with eqv | h
      · subst v
        have e := un r (pr r hr).1 (by omega) q hq s hs dvd div
        simp [e]
      · exact List.mem_cons_of_mem _ (safe v h q hq dvd)
  · refine ⟨[],trivial,by simp,?_,?_⟩
    · simpa using hr
    · intro v hv q hq dvd
      have eq : v=r := by simpa using hv
      exact (child ⟨q,hq,eq ▸ dvd⟩).elim
termination_by P.sup id - r
decreasing_by
  have cap : s ≤ P.sup id := Finset.le_sup (f:=id) hs
  omega

def smoothRoot (r : ℕ) : Prop := ∀ c : ℕ, c.Prime → 5 ≤ c → ¬ c ∣ r+1

theorem forest_product (P : Finset ℕ) (pr : ∀ x ∈ P, x.Prime ∧ 7 ≤ x)
    (cl : closed P) (un : uniqueUse P) (W : ℕ → ℚ)
    (hW : ∀ r, r.Prime → 7 ≤ r → smoothRoot r → ∀ xs, legal r xs → pathProduct r xs ≤ W r) :
    ∃ R : Finset ℕ, R ⊆ P ∧ (∀ r ∈ R, smoothRoot r) ∧
      (∏ p ∈ P, ((p:ℚ)+1)/p) ≤ ∏ r ∈ R, W r := by
  classical
  by_cases empty : P.Nonempty
  · let r := P.min' empty
    have hr : r ∈ P := P.min'_mem _
    have hr7 := (pr r hr).2
    have smooth : smoothRoot r := by
      intro c cp hc hd
      have cm := cl c cp hc r hr hd
      obtain ⟨k,hk,_,_,eq⟩ := edge_multiplier pr cl cm hr hd
      have gg : 2*c ≤ r+1 := eq ▸ Nat.mul_le_mul_right c hk
      have minimal : r ≤ c := P.min'_le _ cm
      omega
    obtain ⟨xs,leg,nd,inside,safe⟩ := extract_path pr cl un r hr
    let path := (r::xs).toFinset
    let Q := P \ path
    have sub : path ⊆ P := fun x hx => (inside x (List.mem_toFinset.mp hx)).1
    have rem : ∀ x ∈ Q, x ∈ P := fun _ hx => (mem_sdiff.mp hx).1
    have prQ : ∀ x ∈ Q, x.Prime ∧ 7 ≤ x := fun x hx => pr x (rem x hx)
    have clQ : closed Q := by
      intro c cp hc q hq hd
      refine mem_sdiff.mpr ⟨cl c cp hc q (rem q hq) hd,?_⟩
      intro cpath
      exact (mem_sdiff.mp hq).2 (List.mem_toFinset.mpr (safe c (List.mem_toFinset.mp cpath) q (rem q hq) hd))
    have unQ : uniqueUse Q := fun c cp hc p hp q hq =>
      un c cp hc p (rem p hp) q (rem q hq)
    have rp : r ∈ path := List.mem_toFinset.mpr (List.mem_cons_self ..)
    have rn : r ∉ Q := fun h => (mem_sdiff.mp h).2 rp
    have proper : Q ⊂ P := Finset.ssubset_iff_of_subset (show Q ⊆ P from rem) |>.mpr ⟨r,hr,rn⟩
    have card : Q.card < P.card := Finset.card_lt_card proper
    obtain ⟨R,hR,hroots,hprod⟩ := forest_product Q prQ clQ unQ W hW
    have nr : r ∉ R := fun h => rn (hR h)
    refine ⟨insert r R,insert_subset hr (fun _ h => rem _ (hR h)),?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with e | h
      · exact e ▸ smooth
      · exact hroots x h
    · let f := fun p : ℕ => ((p:ℚ)+1)/p
      have pathBound : path.prod f ≤ W r := by
        rw [show path.prod f = (List.map f (r::xs)).prod from List.prod_toFinset f nd]
        exact hW r (pr r hr).1 hr7 smooth xs leg
      have posQ : 0 ≤ Q.prod f := prod_nonneg (fun i _ => by change 0 ≤ ((i:ℚ)+1)/(i:ℚ); positivity)
      have posW : 0 ≤ W r := (prod_nonneg (fun i (_ : i ∈ path) => by change 0 ≤ ((i:ℚ)+1)/(i:ℚ); positivity)).trans pathBound
      rw [prod_insert nr,← Finset.prod_sdiff sub]
      change Q.prod f * path.prod f ≤ W r * R.prod W
      rw [mul_comm (W r)]
      exact mul_le_mul hprod pathBound (by exact prod_nonneg (fun i _ => by change 0 ≤ ((i:ℚ)+1)/(i:ℚ); positivity))
        (posQ.trans hprod)
  · have pe := Finset.not_nonempty_iff_eq_empty.mp empty
    exact ⟨∅,by simp,by simp,by simp [pe]⟩
termination_by P.card
decreasing_by exact card

#print axioms extract_path
#print axioms forest_product
end SingleThreeCore
