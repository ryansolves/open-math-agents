import Mathlib

namespace SingleThreeCore

def pathOK (r : ℕ) : List ℕ → Prop
  | [] => True
  | s :: rest => 2*r ≤ s+1 ∧ pathOK s rest

def pathProduct (r : ℕ) (rest : List ℕ) : ℚ :=
  ((r : ℚ)+1)/r * (rest.map (fun s : ℕ => ((s : ℚ)+1)/s)).prod

theorem path_cap {r : ℕ} {rest : List ℕ} (hr : 2 ≤ r) (h : pathOK r rest) :
    pathProduct r rest ≤ ((r : ℚ)+1)/(r-1) := by
  induction rest generalizing r with
  | nil =>
    simp only [pathProduct, List.map_nil, List.prod_nil, mul_one]
    have hr' : (2:ℚ) ≤ r := by exact_mod_cast hr
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  | cons s tail ih =>
    obtain ⟨hs, htail⟩ := h
    have hs2 : 2 ≤ s := by omega
    have hrest := ih hs2 htail
    have hr' : (2:ℚ) ≤ r := by exact_mod_cast hr
    have hs' : (2:ℚ) ≤ s := by exact_mod_cast hs2
    have hg : (2:ℚ)*r ≤ s+1 := by exact_mod_cast hs
    have hrat : ((s:ℚ)+1)/(s-1) ≤ (r:ℚ)/(r-1) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith
    calc pathProduct r (s::tail) = ((r:ℚ)+1)/r * pathProduct s tail := by
          simp [pathProduct, mul_assoc]
         _ ≤ ((r:ℚ)+1)/r * ((r:ℚ)/(r-1)) :=
          mul_le_mul_of_nonneg_left (hrest.trans hrat) (by positivity)
         _ = _ := by field_simp

def trial (n : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47].all (fun p => n == p || n % p != 0)

def chainBound : ℕ → ℕ → ℚ
  | 0,r => ((r:ℚ)+1)/(r-1)
  | depth+1,r =>
    let options := [2,4,6,8,12].map fun k : ℕ =>
      if trial (k*r-1) then chainBound depth (k*r-1) else 1
    ((r:ℚ)+1)/r * options.foldl max ((14*r:ℚ)/(14*r-2))

def rootBound (u v : ℕ) : ℚ :=
  let r := 2^u*3^v-1
  if 7 ≤ r ∧ trial r then chainBound 3 r else 1

def smallProduct : ℚ :=
  ((List.range 16).map fun i => ((List.range 11).map (rootBound (i+1))).prod).prod

def tailSum : ℚ := 6/(2^16) + 2/(3^10)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem certificate : smallProduct/(1-tailSum) < 187/100 := by decide +kernel

#print axioms path_cap
#print axioms certificate
end SingleThreeCore
