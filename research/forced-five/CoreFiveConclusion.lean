import CoreFiveForest
import CoreFiveBoxes

namespace SingleThreeCore
open Finset

def coord (r : ℕ) : Pair := ((r+1).factorization 2-1,(r+1).factorization 3)

theorem decode {r : ℕ} (rp : r.Prime) (hr : 7 ≤ r) (hs : smoothRoot r) :
    r+1=2^((coord r).1+1)*3^(coord r).2 := by
  have oddR := rp.odd_of_ne_two (by omega)
  have dt : 2 ∣ r+1 := by obtain ⟨k,hk⟩ := oddR; omega
  have up := Nat.prime_two.factorization_pos_of_dvd (by omega : r+1 ≠ 0) dt
  have sub : (r+1).primeFactors ⊆ ({2,3}:Finset ℕ) := by
    intro c hc
    obtain ⟨cp,cd,_⟩ := Nat.mem_primeFactors.mp hc
    have small : c ≤ 4 := by by_contra! hh; exact hs c cp hh cd
    have cases' : ∀ k : ℕ, k ≤ 4 → k.Prime → k=2 ∨ k=3 := by
      intro k hk
      interval_cases k <;> decide
    simpa using cases' c small cp
  have eq := Nat.prod_primeFactors_pow_factorization (n:=r+1) (by omega)
  rw [Finset.prod_subset sub (fun p _ hp => by
    have hz : (r+1).factorization p=0 := by
      exact Finsupp.notMem_support_iff.mp hp
    simp [hz])] at eq
  simpa [coord,show (r+1).factorization 2-1+1=(r+1).factorization 2 by omega] using eq

theorem root_majorizes {r : ℕ} (rp : r.Prime) (hr : 7 ≤ r) (hs : smoothRoot r)
    (xs : List ℕ) (leg : legal r xs) : pathProduct r xs ≤ boxWeight (coord r) := by
  have eq := decode rp hr hs
  have back : 2^((coord r).1+1)*3^(coord r).2-1=r := by omega
  unfold boxWeight
  split
  · simpa [rootBound,back,hr,trial_accepts_prime rp] using legal_path_bound hr leg 3
  · have hr' : (7:ℚ) ≤ r := by exact_mod_cast hr
    have eq' : (r:ℚ)+1 = (2:ℚ)^((coord r).1+1)*3^(coord r).2 := by exact_mod_cast eq
    have mass : rootMass (coord r) = 4/((r:ℚ)+1) := by
      rw [rootMass,eq']
      simp [div_eq_mul_inv,mul_assoc,mul_comm]
    rw [mass]
    apply (path_cap (show 2 ≤ r by omega) (legal_geometry hr leg)).trans
    have ha : (0:ℚ)<r-1 := by linarith
    have hb : (0:ℚ)<r+1 := by linarith
    field_simp
    nlinarith

theorem prime_set_abundancy (P : Finset ℕ) (pr : ∀ p∈P,p.Prime ∧ 7 ≤ p)
    (cl : closed P) (un : uniqueUse P) :
    100*(∏ p∈P,(p+1)) ≤ 187*(∏ p∈P,p) := by
  classical
  obtain ⟨R,sub,smooth,bound⟩ := forest_product P pr cl un (fun r => boxWeight (coord r))
    (fun _ rp hr hs xs leg => root_majorizes rp hr hs xs leg)
  have inject : Set.InjOn coord ↑R := by
    intro r hr s hs eq
    obtain ⟨rr,r7⟩ := pr r (sub hr)
    obtain ⟨ss,s7⟩ := pr s (sub hs)
    have dr := decode rr r7 (smooth r hr)
    have ds := decode ss s7 (smooth s hs)
    rw [eq] at dr
    omega
  have total := weight_budget (R.image coord)
  rw [Finset.prod_image inject] at total
  have result := bound.trans total
  rw [Finset.prod_div_distrib] at result
  have pos : 0 < ∏ p ∈ P,(p:ℚ) := Finset.prod_pos (fun p hp => by exact_mod_cast (pr p hp).1.pos)
  have mul := (div_le_iff₀ pos).mp result
  have clean : (100:ℚ)*(∏ p∈P,((p:ℚ)+1)) ≤ 187*(∏ p∈P,(p:ℚ)) := by linarith
  have lifted : ((100*(∏ p∈P,(p+1)) : ℕ):ℚ) ≤ ((187*(∏ p∈P,p) : ℕ):ℚ) := by
    push_cast
    exact clean
  exact_mod_cast lifted

#print axioms prime_set_abundancy
end SingleThreeCore
