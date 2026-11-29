import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H4_R1

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! A shared prime divides two distinct unitary-divisor factors, so its square divides n. Credit: @ryansolves. -/

/- Both 2 and 3 are quadratic nonresidues at every prime congruent to five modulo twenty-four. -/
namespace DoubleSeedResidue

theorem minus {p : ℕ} (pp : p.Prime) (res : p%24=5) :
    p∣1+2^(p/2) ∧ p∣1+3^(p/2) := by
  letI : Fact p.Prime := ⟨pp⟩
  letI : Fact (3:ℕ).Prime := ⟨Nat.prime_three⟩
  have m2 : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two (by omega),ZMod.χ₈_nat_mod_eight,show p%8=5 by omega]
    decide
  have m3 : legendreSym p 3 = -1 := by
    have swap:=legendreSym.quadratic_reciprocity_one_mod_four (p:=p) (q:=3) (by omega) (by decide)
    have rem : (p:ℤ)%3=2 := by exact_mod_cast (show p%3=2 by omega)
    change legendreSym 3 (p:ℤ)=legendreSym p 3 at swap
    rw [←swap,legendreSym.mod]
    change legendreSym 3 ((p:ℤ)%3) = -1
    rw [rem]
    norm_num
  have lift (b : ℕ) (h : legendreSym p b = -1) : p∣1+b^(p/2) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have v:=legendreSym.eq_pow p (b : ℤ)
    rw [h] at v
    push_cast at v ⊢
    rw [←v]
    ring
  exact ⟨lift 2 (by simpa using m2),lift 3 (by simpa using m3)⟩

theorem shift {p a b : ℕ} (r : p%24=5) (h : p∣1+b^(p/2))
    (even : a%4=2) (d : p/4 ∣ a/2) : p∣1+b^a := by
  obtain ⟨u,hu⟩:=d
  have oddD : Odd (p/4) := Nat.odd_iff.mpr (by omega)
  have oddA : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  have oddU : Odd u := Odd.of_dvd_nat oddA (hu ▸ dvd_mul_left _ _)
  have half : p/2=2*(p/4) := by omega
  have exp : a=(p/2)*u := by rw [half,mul_assoc,←hu];omega
  rw [exp,pow_mul]
  exact h.trans (by simpa [Nat.add_comm] using oddU.nat_add_dvd_pow_add_pow (b^(p/2)) 1)
end DoubleSeedResidue

/- Simultaneous binary and ternary exponent congruences force arbitrarily many repeated odd primes. -/
namespace RepeatedSeedCollision
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq)

theorem square {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (three : 3∣n)
    (pp : p.Prime) (odd : p≠2)
    (two : p∣1+2^(padicValNat 2 n)) (ternary : p∣1+3^(n.factorization 3)) : p^2∣n := by
  have m2:=Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have m3:=Nat.mem_primeFactors.mpr ⟨Nat.prime_three,three,hn.2.ne'⟩
  have sub : ({2,3}:Finset ℕ)⊆n.primeFactors := by
    intro q h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  have d:=Finset.prod_dvd_prod_of_subset _ _ (fun r => 1+r^n.factorization r) sub
  rw [Finset.prod_pair (by decide : (2:ℕ)≠3),fact2_eq,prod_eq_two_mul hn] at d
  have joint : p^2∣2*n := (show p^2∣(1+2^padicValNat 2 n)*(1+3^n.factorization 3) by
    simpa [pow_two] using Nat.mul_dvd_mul two ternary).trans d
  exact ((Nat.coprime_primes pp Nat.prime_two).mpr odd).pow_left 2 |>.dvd_of_dvd_mul_left joint

theorem force {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (three : 3∣n)
    (pp : p.Prime) (res : p%24=5)
    (a4 : padicValNat 2 n %4=2) (e4 : n.factorization 3 %4=2)
    (da : p/4∣(padicValNat 2 n)/2) (de : p/4∣(n.factorization 3)/2) : p^2∣n := by
  obtain ⟨x,y⟩:=DoubleSeedResidue.minus pp res
  exact square hn three pp (by omega) (DoubleSeedResidue.shift res x a4 da) (DoubleSeedResidue.shift res y e4 de)


end RepeatedSeedCollision

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H4_R1.H1 := fun _ _ hn three pp res a e da de =>
  RepeatedSeedCollision.force hn three pp res a e da de
