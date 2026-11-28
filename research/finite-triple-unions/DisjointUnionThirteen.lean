import Mathlib

namespace DisjointUnionThirteen
open Finset

/-- The thirteen-point degree obstruction after applying the certified
twelve-point deletion bounds. Here l is the ordinary degree in the
center's link and d is the degree in the original triple system. -/
theorem no_seventy_one_profile (D : ℕ) (d l : Fin 12 → ℕ)
    (total : (∑ y, d y) + D = 213) (endpoints : (∑ y, l y) = 2*D)
    (largest : ∀ y, d y ≤ D) (ordinary : ∀ y, l y ≤ 11)
    (low : ∀ y, 14 ≤ d y)
    (cap20 : D ≤ 20 → ∀ y, 17 ≤ d y)
    (cap34 : D ≤ 34 → ∀ y, 16 ≤ d y)
    (cap41 : D ≤ 41 → ∀ y, 15 ≤ d y)
    (medium : D=21 → ∀ y, d y=16 → l y=0)
    (high : 42≤D → ∀ y, d y=14 → l y+42≤D) : False := by
  have lower {k : ℕ} (h : ∀ y, k ≤ d y) : 12*k + D ≤ 213 := by
    have u := sum_le_sum (s := (univ : Finset (Fin 12))) (fun y _ => h y)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at u
    omega
  have upper : 213 ≤ 13*D := by
    have u := sum_le_sum (s := (univ : Finset (Fin 12))) (fun y _ => largest y)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at u
    omega
  by_cases sm : D ≤ 20
  · have := lower (cap20 sm)
    omega
  by_cases md : D ≤ 34
  · have bound := lower (cap34 md)
    have eq : D=21 := by omega
    have each (y : Fin 12) : d y = 16 := by
      have hy : y ∈ (univ : Finset (Fin 12)) := mem_univ _
      have u := sum_le_sum (s := univ.erase y) (fun z _ => cap34 md z)
      have c : (univ.erase y).card = 11 := by simp [card_erase_of_mem hy]
      simp only [sum_const,c,smul_eq_mul] at u
      have v := sum_erase_add (univ : Finset (Fin 12)) d hy
      have w := cap34 md y
      omega
    have zeros : ∀ y, l y = 0 := fun y => medium eq y (each y)
    simp [zeros,eq] at endpoints
  by_cases middle : D ≤ 41
  · have := lower (cap41 middle)
    omega
  have big : 42 ≤ D := by omega
  have maxD : D ≤ 45 := by have := lower low; omega
  have point (y : Fin 12) :
      l y + (53-D)*14 ≤ (D-42) + (53-D)*d y := by
    have a := high big y
    have b := low y
    have c := ordinary y
    interval_cases D <;> omega
  have h := sum_le_sum (s := (univ : Finset (Fin 12))) (fun y _ => point y)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ← mul_sum,endpoints] at h
  interval_cases D <;> omega

#print axioms no_seventy_one_profile
end DisjointUnionThirteen
