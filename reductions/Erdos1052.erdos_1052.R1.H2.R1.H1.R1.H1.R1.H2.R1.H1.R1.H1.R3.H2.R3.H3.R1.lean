import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Uniform bound in the paying-root case via a bound on individual ternary charges and distinct large successor primes. -/

/- Every odd seed root is one or three modulo eight. -/
namespace OddPrimeEight
theorem classes {a r : ℕ} (odd : Odd a) (rp : r.Prime) (rl : 3<r) (dvd : r∣2^a+1) :
    r%8=1 ∨ r%8=3 := by
  letI : Fact r.Prime := ⟨rp⟩
  obtain ⟨k,hk⟩:=odd
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  push_cast at zero
  have power : (2:ZMod r)^a = -1 := eq_neg_of_add_eq_zero_left zero
  apply (ZMod.exists_sq_eq_neg_two_iff (p:=r) (by omega)).mp
  refine ⟨(2:ZMod r)^(k+1),?_⟩
  rw [←pow_add,show k+1+(k+1)=a+1 by omega,pow_succ,power]
  ring

theorem shift {a r : ℕ} (odd : Odd a) (rp : r.Prime) (rl : 3<r) (dvd : r∣2^a+1) :
    (r+1)%8=2 ∨ (r+1)%8=4 := by
  have h:=classes odd rp rl dvd
  omega

theorem alternating {a r : ℕ} (odd : Odd a) (rp : r.Prime) (rl : 3<r) (dvd : r∣2^a+1)
    (rs : r%3=2) : r%24=11 ∨ r%24=17 := by
  have rh:=classes odd rp rl dvd
  have eq8 := Nat.mod_mod_of_dvd r (by decide : 8∣24)
  have eq3 := Nat.mod_mod_of_dvd r (by decide : 3∣24)
  have h : ∀ x : Fin 24, (x.val%8=1 ∨ x.val%8=3) → x.val%3=2 → x.val=11 ∨ x.val=17 := by decide
  exact h ⟨r%24,Nat.mod_lt _ (by decide)⟩ (eq8 ▸ rh) (eq3.trans rs)

end OddPrimeEight

/- A squarefree odd part and the two small prime-power bounds force a large successor. -/
namespace OddPrimeLargeChild
theorem large_factor {m L : ℕ} (two : ¬8∣m) (three : ¬81∣m)
    (simple : ∀s : ℕ, s.Prime → 3<s → ¬s*s∣m)
    (big : 108*Nat.factorial L < m) :
    ∃s : ℕ, s.Prime ∧ L<s ∧ s∣m := by
  by_contra! none
  have divides : m∣108*Nat.factorial L := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro s k sp hd
    rcases eq_or_ne s 2 with rfl|s2
    · have lim : k≤2 := by
        by_contra! bad
        exact two ((pow_dvd_pow 2 bad).trans hd)
      exact ((pow_dvd_pow 2 lim).trans (by decide : 2^2∣108)).trans (dvd_mul_right _ _)
    rcases eq_or_ne s 3 with rfl|s3
    · have lim : k≤3 := by
        by_contra! bad
        exact three ((pow_dvd_pow 3 bad).trans hd)
      exact ((pow_dvd_pow 3 lim).trans (by decide : 3^3∣108)).trans (dvd_mul_right _ _)
    have gt : 3<s := by have := sp.two_le; omega
    have lim : k≤1 := by
      by_contra! bad
      exact simple s sp gt (by simpa [pow_two] using (pow_dvd_pow s bad).trans hd)
    interval_cases k
    · simp
    · simp only [pow_one] at hd ⊢
      have small : s≤L := by by_contra! large; exact none s sp large hd
      exact (Nat.dvd_factorial sp.pos small).trans (dvd_mul_left _ _)
  have h:=Nat.le_of_dvd (Nat.mul_pos (by decide : 0<108) (Nat.factorial_pos L)) divides
  omega

end OddPrimeLargeChild

/- Every sufficiently large seed root has a different large nonseed successor. -/
namespace OddPrimeMatching
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3 (primes_in_support)

theorem count {p L : ℕ} (pp : p.Prime) (po : Odd p) (big : 2^130≤p)
    (cap : ∀z∈((fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] ((2^p+1).primeFactors.filter (3<·))),z∣2^p+1 → ¬81∣z+1)
    (cut : 3≤L) (large : 108*Nat.factorial L≤2*p)
    (dis : Disjoint (((fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] ((2^p+1).primeFactors.filter (3<·)))) {7,17,67,83,331,661}) (eleven : 11∈((fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] ((2^p+1).primeFactors.filter (3<·))))
    (E : (2^p+1)*8192*(∏q∈((fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] ((2^p+1).primeFactors.filter (3<·))),(q+1))=2^(p+1)*6561*(∏q∈((fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] ((2^p+1).primeFactors.filter (3<·))),q)) :
    let roots := (2^p+1).primeFactors.filter (3<·)
    roots.card ≤ ((((fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] ((2^p+1).primeFactors.filter (3<·)))).filter (fun q => L<q ∧ ¬q∣2^p+1)).card := by
  classical
  intro roots
  have qp:=primes_in_support p
  have pr (r : ℕ) (h : r∈roots) : r.Prime ∧ 3<r ∧ r∣2^p+1 := by
    obtain ⟨h,t⟩:=Finset.mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors h,t,Nat.dvd_of_mem_primeFactors h⟩
  have pair (q : ℕ) (h : q∈((fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] ((2^p+1).primeFactors.filter (3<·)))) : q.Prime ∧ q≠2 := by
    have data:=qp q h
    exact ⟨data.1,by omega⟩
  obtain ⟨closed,seed,unique,separate,_,sq,_,_⟩ := facts pair (prime_dvd_prime_pow (e:=8) Nat.prime_three) E
  have away {q : ℕ} (b : 3<q) : q∉({3}:Finset ℕ) := by simp; omega
  have belongs (r : ℕ) (h : r∈roots) : r∈((fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] ((2^p+1).primeFactors.filter (3<·))) := by
    obtain ⟨rp,rl,rd⟩:=pr r h
    exact seed r rp (by omega) (away rl) rd
  have child (r : ℕ) (h : r∈roots) : ∃s : ℕ, s.Prime ∧ L<s ∧ s∣r+1 := by
    obtain ⟨rp,rl,rd⟩:=pr r h
    have grow:=(OddPrimeRoots.progression pp po rp rl rd).2
    have bin:=OddPrimeEight.shift po rp rl rd
    exact OddPrimeLargeChild.large_factor (by omega)
      (cap r (belongs r h) rd)
      (fun c cp cg => sq c cp (by omega) (away cg) r (belongs r h)) (by omega)
  let f (r : ℕ) := if h : r∈roots then (child r h).choose else 0
  have spec (r : ℕ) (h : r∈roots) : (f r).Prime ∧ L<f r ∧ f r∣r+1 := by
    simpa only [f,dif_pos h] using (child r h).choose_spec
  apply Finset.card_le_card_of_injOn f
  · intro r hr
    obtain ⟨sp,sl,sd⟩:=spec r hr
    have mem:=belongs r hr
    exact Finset.mem_filter.mpr ⟨closed _ sp (by omega) (away (by omega)) r mem sd,
      sl,fun ds => separate _ sp (by omega) (away (by omega)) ds r mem sd⟩
  · intro r hr t ht he
    obtain ⟨sp,sl,sd⟩:=spec r hr
    have td:=(spec t ht).2.2
    exact unique _ sp (by omega) (away (by omega)) r (belongs r hr) t (belongs t ht) sd (he ▸ td)

end OddPrimeMatching

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3_H3_R1

/-- Bound the ternary charge of each individual seed root. -/
def H1 : Prop :=
  ∀p : ℕ, p.Prime → 2^130≤p →
    let roots := (2^p+1).primeFactors.filter (3<·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11∈Q →
    (2^p+1)*8192*(∏q∈Q,(q+1))=2^(p+1)*6561*(∏q∈Q,q) →
    ∀z∈Q,z∣2^p+1 → ¬81∣z+1

/-- Bound exponents admitting distinct large nonseed successors at every admissible cutoff. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, 2^130≤p → p.Prime →
    let roots := (2^p+1).primeFactors.filter (3<·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11∈Q →
    (2^p+1)*8192*(∏q∈Q,(q+1))=2^(p+1)*6561*(∏q∈Q,q) →
    3≤roots.card → (∀r∈roots,2*p∣r-1) → (∃r∈roots,2*p+1≤r ∧ 3∣r+1) →
    (∀L : ℕ,3≤L → 108*Nat.factorial L≤2*p → roots.card≤(Q.filter (fun q => L<q ∧ ¬q∣2^p+1)).card) →
    (∀r∈roots, r%3=2 → (r%24=11 ∨ r%24=17)) → p≤B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3.H3 := by
  rintro cap ⟨B,rest⟩
  refine ⟨max (2^130) B,?_⟩
  intro p rootsMin pp roots Q dis eleven E count prog paying
  by_cases big : 2^130≤p
  swap
  · exact (by omega : p≤2^130).trans (le_max_left _ _)
  have po := pp.odd_of_ne_two (by omega)
  have bound := cap p pp big dis eleven E
  apply (le_max_right _ B).trans' (rest p big pp dis eleven E count prog paying ?_ ?_)
  · intro L cut large
    exact OddPrimeMatching.count pp po big bound cut large dis eleven E
  · intro r hr res
    obtain ⟨rf,rl⟩:=Finset.mem_filter.mp hr
    exact OddPrimeEight.alternating po (Nat.prime_of_mem_primeFactors rf) rl (Nat.dvd_of_mem_primeFactors rf) res


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3_H3_R1
