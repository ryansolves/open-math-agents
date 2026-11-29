import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3_H2_R1

/-! The exponent-eleven balance gives at most seven ternary-paying vertices. Assign an individual successor to each seed root nineteen modulo twenty-four. -/

/- Each distinct prime taken from the binary seed or from a shifted factor consumes one indivisible copy of three. -/
namespace ElevenOddBudget
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (three_dvd_two_pow_add_one)

theorem limit {M : ℕ} {P : Finset ℕ} (mo : Odd M)
    (qp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠3)
    (D : (2^M+1)*8192*(∏p∈P,(p+1))=2^(M+1)*6561*(∏p∈P,p)) :
    let T:=P.filter (fun s => 3∣s+1)
    T.card≤7 ∧ (3∣M → T.card≤6) := by
  intro T
  have paid : 3^T.card∣∏q∈P,(q+1) := by
    have v : 3^T.card∣∏q∈T,(q+1) := by
      rw [←Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q h => (Finset.mem_filter.mp h).2
    exact v.trans (Finset.prod_dvd_prod_of_subset T P _ (Finset.filter_subset _ _))
  have no : ¬3^9∣(2^M+1)*8192*(∏q∈P,(q+1)) := by
    intro h
    rw [D] at h
    have scale : 3^8*3∣3^8*(2^(M+1)*(∏q∈P,q)) := by convert h using 1 <;> ring
    have third:=Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3^8) scale
    rcases Nat.prime_three.dvd_mul.mp third with two|p
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow two)
    obtain ⟨q,hq,div⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp p
    exact (qp q hq).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (qp q hq).1).mp div).symm
  constructor
  · by_contra! fail
    apply no
    rw [show (3:ℕ)^9=3*3^8 by decide]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left (three_dvd_two_pow_add_one (Nat.odd_iff.mp mo)) _)
      ((pow_dvd_pow 3 (by omega : 8≤T.card)).trans paid)
  · intro dm
    obtain ⟨k,hk⟩:=dm
    have ko:=Odd.of_dvd_nat mo (hk ▸ dvd_mul_left k 3)
    have nine : 9∣2^M+1 := by
      rw [hk,pow_mul]
      simpa only [show (2:ℕ)^3=8 by decide,show (8:ℕ)+1=9 by decide,one_pow] using ko.nat_add_dvd_pow_add_pow (8:ℕ) 1
    by_contra! fail
    apply no
    rw [show (3:ℕ)^9=9*3^7 by decide]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left nine _) ((pow_dvd_pow 3 (by omega : 7≤T.card)).trans paid)
end ElevenOddBudget

namespace ElevenRootInjection
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow exists_prime_mod3)
theorem bound {p : ℕ} {Q : Finset ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2)
    (E : (2^p+1)*8192*(∏q∈Q,(q+1))=2^(p+1)*6561*(∏q∈Q,q)) :
    ((2^p+1).primeFactors.filter (fun r => 3<r ∧ r%24=19)).card ≤ (Q.filter (fun s => 3∣s+1)).card := by
  classical
  let T := (2^p+1).primeFactors.filter (fun r => 3<r ∧ r%24=19)
  obtain ⟨closed,seed,unique,_,_,_,_,_⟩ := facts pr (prime_dvd_prime_pow (e:=8) Nat.prime_three) E
  have inQ (r : ℕ) (hr : r∈T) : r∈Q := by
    obtain ⟨rf,rl,_⟩:=Finset.mem_filter.mp hr
    exact seed r (Nat.prime_of_mem_primeFactors rf) (by omega) (by simp; omega) (Nat.dvd_of_mem_primeFactors rf)
  have child (r : ℕ) (hr : r∈T) : ∃s : ℕ,s.Prime ∧ 3<s ∧ s∣r+1 ∧ s%3=2 := by
    have res := (Finset.mem_filter.mp hr).2.2
    obtain ⟨s,sp,sd,s3⟩ := exists_prime_mod3 ((r+1)/4) (by omega)
    have gt := sp.two_le
    have sl : 3<s := by
      by_contra! fail
      have e : s=2 := by omega
      subst s
      omega
    exact ⟨s,sp,sl,sd.trans (Nat.div_dvd_of_dvd (by omega : 4∣r+1)),s3⟩
  let f (r : ℕ) := if hr : r∈T then (child r hr).choose else 0
  have spec (r : ℕ) (hr : r∈T) : (f r).Prime ∧ 3<f r ∧ f r∣r+1 ∧ f r%3=2 := by
    simpa only [f,dif_pos hr] using (child r hr).choose_spec
  apply Finset.card_le_card_of_injOn (s:=T) f
  · intro r hr
    obtain ⟨sp,sl,sd,s3⟩ := spec r hr
    exact Finset.mem_filter.mpr ⟨closed _ sp (by omega) (by simp;omega) r (inQ r hr) sd,by omega⟩
  · intro r hr t ht eq
    obtain ⟨sp,sl,sd,_⟩:=spec r hr
    have td:=(spec t ht).2.2.1
    exact unique _ sp (by omega) (by simp;omega) r (inQ r hr) t (inQ t ht) sd (eq ▸ td)
end ElevenRootInjection

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3_H2_R1.H1 := by
  intro m P odd qp E count
  have alloc:=ElevenRootInjection.bound (fun q h => ⟨(qp q h).1,(qp q h).2.1⟩) E
  have budget:=ElevenOddBudget.limit odd qp E
  exact ⟨alloc,alloc.trans budget.1,fun h => alloc.trans (budget.2 h)⟩
