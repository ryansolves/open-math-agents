import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Tactic

namespace Erdos142FiveWitness

open Finset

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def collision (mask step : ℕ) : ℕ :=
  mask &&& (mask >>> step) &&& (mask >>> (2 * step)) &&&
    (mask >>> (3 * step)) &&& (mask >>> (4 * step))

def noFive (mask n : ℕ) : Bool :=
  (List.range (n / 4)).all fun i => collision mask (i + 1) == 0

def witness (mask n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun x => mask.testBit (x - 1)

private theorem free_of_noAP {A : Set ℕ} {k : ℕ} (hk : 1 < k)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) :
    A.IsAPOfLengthFree k := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  intro T hsub hT
  obtain ⟨a, d, hcard, hterms⟩ := hT
  have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
    rw [hterms]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hd : 0 < d := by
    by_contra! h
    have he : d = 0 := Nat.eq_zero_of_le_zero h
    have hs : T = {a} := by
      apply Set.Subset.antisymm
      · rw [hterms, he]
        rintro _ ⟨i, -, rfl⟩
        simp
      · apply Set.singleton_subset_iff.mpr
        simpa using hmem 0 (by omega)
    rw [hs] at hcard
    exact hk'.ne (by simpa using hcard)
  exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

private theorem card_le_r {k n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 n)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Set.IsAPOfLengthFree.maxCard k n := by
  unfold Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨n, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using card_le_card hU

theorem lower {mask n size : ℕ} (check : noFive mask n = true)
    (large : size ≤ (witness mask n).card) : size ≤ Set.IsAPOfLengthFree.maxCard 5 n := by
  exact large.trans (card_le_r (Finset.filter_subset _ _) (free_of_noAP (by decide) (by
    rintro ⟨a, d, hd, h⟩
    have ha := (mem_Icc.mp (mem_filter.mp (h 0 (by decide))).1).1
    have hn := (mem_Icc.mp (mem_filter.mp (h 4 (by decide))).1).2
    simp only [zero_mul, add_zero] at ha
    have hindex : d - 1 ∈ List.range (n / 4) := List.mem_range.mpr (by omega)
    have htest := List.all_eq_true.mp check (d - 1) hindex
    have hd' : d - 1 + 1 = d := by omega
    rw [hd'] at htest
    have hzero : collision mask d = 0 := beq_iff_eq.mp htest
    have hbit (i : ℕ) (hi : i < 5) : mask.testBit (i * d + (a - 1)) = true := by
      have he : i * d + (a - 1) = a + i * d - 1 := by omega
      rw [he]
      exact (mem_filter.mp (h i hi)).2
    have hstart : mask.testBit (a - 1) = true := by simpa using hbit 0 (by decide)
    have hstep : mask.testBit (d + (a - 1)) = true := by simpa using hbit 1 (by decide)
    have hz := congrArg (fun m : ℕ => m.testBit (a - 1)) hzero
    simp [collision, Nat.testBit_and, Nat.testBit_shiftRight, hstart, hstep,
      hbit 2 (by decide), hbit 3 (by decide), hbit 4 (by decide)] at hz
  )))

-- Uses @jojo259 team note 182795 above. Residues are indexed by x-1.
def mixedMask : ℕ := 1303023109258596375121410477813143297783741
theorem mixed_lower : 80 ≤ Set.IsAPOfLengthFree.maxCard 5 140 :=
  lower (mask := mixedMask) (by decide) (by decide)
def fiberCounts (mask : ℕ) : List ℕ := (List.range 5).map fun r =>
  ((List.range 28).filter fun i => mask.testBit (5*i + r)).length
theorem mixed_counts : fiberCounts mixedMask = [19, 1, 20, 20, 20] := by decide
#print axioms mixed_lower
#print axioms mixed_counts
end Erdos142FiveWitness
