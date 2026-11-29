import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic
/-! Exponent progressions forcing many distinct primes to high multiplicity in a unitary perfect number. Credit: @ryansolves. -/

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

theorem arbitrary (k : ℕ) : ∃D : ℕ, Odd D ∧
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀S : Finset ℕ,
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → 3∈S →
    padicValNat 2 n %4=2 → n.factorization 3 %4=2 →
    D∣(padicValNat 2 n)/2 → D∣(n.factorization 3)/2 → k+1≤S.card := by
  classical
  have infinite := Nat.infinite_setOfPred_prime_and_modEq (q:=24) (a:=5) (by decide) (by decide)
  obtain ⟨T,sub,card⟩:=infinite.exists_subset_card_eq k
  let D:=∏p∈T,p/4
  have data (p : ℕ) (m : p∈T) : p.Prime ∧ p%24=5 := sub m
  have oddD : Odd D := Nat.odd_iff.mpr (by
    by_contra! bad
    have dv : 2∣D := by omega
    obtain ⟨p,m,div⟩:=(Nat.prime_two.prime.dvd_finsetProd_iff (fun p : ℕ => p/4)).mp dv
    have congr:=(data p m).2
    omega)
  refine ⟨D,oddD,?_⟩
  intro n hn S spec m3 a4 e4 da de
  have three : 3∣n := (by decide : 3∣3^2).trans ((spec 3).mp m3).2.2
  have incl : insert 3 T ⊆ S := by
    intro p h
    rcases mem_insert.mp h with rfl|h
    · exact m3
    obtain ⟨pp,res⟩:=data p h
    have divides : p/4∣D := Finset.dvd_prod_of_mem _ h
    exact (spec p).mpr ⟨pp,by omega,force hn three pp res a4 e4 (divides.trans da) (divides.trans de)⟩
  have apart : 3∉T := by intro m; have z:=(data 3 m).2; norm_num at z
  simpa [Finset.card_insert_of_notMem apart,card] using Finset.card_le_card incl

end RepeatedSeedCollision

namespace RepeatedPrimeValuation
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq)

theorem lift {p a b : ℕ} (pp : p.Prime) (res : p%24=5)
    (d0 : p∣1+b^(p/2)) (a4 : a%4=2) (da : p/4∣a/2) :
    1+padicValNat p a ≤ padicValNat p (1+b^a) := by
  letI : Fact p.Prime := ⟨pp⟩
  obtain ⟨u,hu⟩:=da
  have ou : Odd u := Odd.of_dvd_nat (Nat.odd_iff.mpr (show a/2%2=1 by omega))
    (hu ▸ dvd_mul_left _ _)
  have prod : a=(p/2)*u := by
    rw [show p/2=2*(p/4) by omega,mul_assoc,←hu]
    omega
  have core : ¬p∣p/2 := fun h => by have := Nat.le_of_dvd (by omega : 0<p/2) h;omega
  have unit : ¬p∣b^(p/2) := fun h => by
    have one : p∣1 := (Nat.dvd_add_left h).mp d0
    exact pp.not_dvd_one one
  have v := padicValNat.pow_add_pow (Nat.odd_iff.mpr (by omega) : Odd p)
    (x:=b^(p/2)) (y:=1) (by simpa [Nat.add_comm] using d0) unit ou
  have pos : 1≤padicValNat p (1+b^(p/2)) := one_le_padicValNat_of_dvd (by omega) d0
  rw [prod,pow_mul,padicValNat.mul (by omega) ou.pos.ne',padicValNat.eq_zero_of_not_dvd core,zero_add]
  simpa [Nat.add_comm] using (show 1+padicValNat p u ≤ padicValNat p ((b^(p/2))^u+1^u) by
    rw [v]
    simpa [Nat.add_comm] using Nat.add_le_add_right pos (padicValNat p u))

theorem bound {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (three : 3∣n)
    (pp : p.Prime) (res : p%24=5) (a4 : padicValNat 2 n %4=2)
    (e4 : n.factorization 3 %4=2)
    (da : p/4∣padicValNat 2 n/2) (de : p/4∣n.factorization 3/2) :
    2+padicValNat p (padicValNat 2 n)+padicValNat p (n.factorization 3) ≤ padicValNat p n := by
  letI : Fact p.Prime := ⟨pp⟩
  have incl : ({2,3}:Finset ℕ)⊆n.primeFactors := by
    intro q m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three,three,hn.2.ne'⟩
  have d:=Finset.prod_dvd_prod_of_subset _ _ (fun r => 1+r^n.factorization r) incl
  rw [Finset.prod_pair (by decide : (2:ℕ)≠3),fact2_eq,prod_eq_two_mul hn] at d
  obtain ⟨x,y⟩:=DoubleSeedResidue.minus pp res
  have va:=lift pp res x a4 da
  have ve:=lift pp res y e4 de
  let B:=1+2^padicValNat 2 n
  let C:=1+3^n.factorization 3
  have v : padicValNat p B + padicValNat p C ≤ padicValNat p (2*n) := by
    apply (padicValNat_dvd_iff_le (Nat.mul_ne_zero (by decide : 2≠0) hn.2.ne')).mp
    rw [pow_add]
    exact (Nat.mul_dvd_mul (pow_padicValNat_dvd (p:=p) (n:=B)) (pow_padicValNat_dvd (p:=p) (n:=C))).trans d
  rw [padicValNat.mul (by decide) hn.2.ne',padicValNat.eq_zero_of_not_dvd
    (show ¬p∣2 from fun d => by have := Nat.le_of_dvd (by decide : 0<2) d;omega),zero_add] at v
  dsimp [B,C] at v
  omega

end RepeatedPrimeValuation

namespace RepeatedPrimeProgressions
open Finset

theorem progressions (k h : ℕ) : ∃ (T : Finset ℕ) (D : ℕ),
    T.card=k ∧ Odd D ∧ (∀p∈T,p.Prime ∧ p%24=5) ∧
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3∣n →
    padicValNat 2 n % (4*D)=2*D → n.factorization 3 % (4*D)=2*D →
    ∀p∈T, p^(2*h+2)∣n := by
  classical
  have infinite:=Nat.infinite_setOfPred_prime_and_modEq (q:=24) (a:=5) (by decide) (by decide)
  obtain ⟨T,sub,card⟩:=infinite.exists_subset_card_eq k
  have data (p : ℕ) (m : p∈T) : p.Prime ∧ p%24=5 := sub m
  let D:=∏p∈T,(p/4*p^h)
  have oddD : Odd D := Nat.odd_iff.mpr (by
    by_contra! bad
    have dv : 2∣D := by omega
    obtain ⟨p,m,div⟩:=(Nat.prime_two.prime.dvd_finsetProd_iff (fun p : ℕ => p/4*p^h)).mp dv
    have res:=(data p m).2
    rcases Nat.prime_two.dvd_mul.mp div with d|d
    · omega
    · have r:=Nat.prime_two.dvd_of_dvd_pow d
      omega)
  have extract {x : ℕ} (eq : x%(4*D)=2*D) : x%4=2 ∧ D∣x/2 := by
    have hx : x=2*D+(4*D)*(x/(4*D)) := by rw [←eq,Nat.mod_add_div]
    have shape : x=2*(D*(1+2*(x/(4*D)))) := by
      calc
        x = 2*D+(4*D)*(x/(4*D)) := hx
        _ = _ := by ring
    constructor
    · have odd:=oddD.mul (show Odd (1+2*(x/(4*D))) from Nat.odd_iff.mpr (by omega))
      have rem:=Nat.odd_iff.mp odd
      omega
    · refine ⟨1+2*(x/(4*D)),?_⟩
      omega
  refine ⟨T,D,card,oddD,data,?_⟩
  intro n hn three eqA eqE p m
  obtain ⟨pp,res⟩:=data p m
  letI : Fact p.Prime := ⟨pp⟩
  obtain ⟨a4,da⟩:=extract eqA
  obtain ⟨e4,de⟩:=extract eqE
  have part : p/4*p^h∣D := dvd_prod_of_mem _ m
  have cd : p/4∣D := (dvd_mul_right (p/4) (p^h)).trans part
  have pd : p^h∣D := (dvd_mul_left (p^h) (p/4)).trans part
  have vd {x : ℕ} (x4 : x%4=2) (dx : D∣x/2) : h≤padicValNat p x := by
    apply (padicValNat_dvd_iff_le (by omega : x≠0)).mp
    exact (pd.trans dx).trans (show x/2∣x from ⟨2,by omega⟩)
  have v:=RepeatedPrimeValuation.bound hn three pp res a4 e4 (cd.trans da) (cd.trans de)
  apply (padicValNat_dvd_iff_le hn.2.ne').mpr
  have := vd a4 da
  have := vd e4 de
  omega

end RepeatedPrimeProgressions
