import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.Primorial
/-! A necessary condition for the seventh-power unitary-perfect balance.
For every level t at least 16, some support prime outside the Fermat seed
exceeds 2^(t-2) and divides the successor of a prime of that seed.
The proof bounds the product of the odd parts of all those successors by a
primorial times a fixed power of three. Credit: @ryansolves. -/
/- A number that is squarefree apart from at most five factors of three has a large prime divisor. -/
namespace FiveChargePrimorial

theorem large {m L : ℕ} (cut : 3≤L) (two : ¬4∣m) (three : ¬729∣m)
    (simple : ∀s : ℕ,s.Prime → 3<s → ¬s*s∣m) (big : 81 * 4 ^ L < m) :
    ∃s : ℕ,s.Prime ∧ L<s ∧ s∣m := by
  by_contra! none
  have divides : m∣81*primorial L := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro s k sp hd
    by_cases zero : k=0
    · simp [zero]
    have small : s≤L := le_of_not_gt (fun larger => none s sp larger ((dvd_pow_self s zero).trans hd))
    have once := sp.dvd_primorial_iff.mpr small
    by_cases is3 : s=3
    · subst s
      have lim : k≤5 := by
        by_contra! bad
        exact three ((pow_dvd_pow 3 bad).trans hd)
      exact (pow_dvd_pow 3 lim).trans (Nat.mul_dvd_mul_left 81 once)
    have lim : k≤1 := by
      by_contra! bad
      have sq : s^2∣m := (pow_dvd_pow s bad).trans hd
      by_cases is2 : s=2
      · subst s; exact two sq
      have := sp.two_le
      exact simple s sp (by omega) (by simpa [pow_two] using sq)
    exact (pow_dvd_pow s lim).trans (by simpa using once.trans (dvd_mul_left (primorial L) 81))
  have le:=Nat.le_of_dvd (Nat.mul_pos (by decide : 0<81) (primorial_pos L)) divides
  have up:=Nat.mul_le_mul_left 81 (primorial_le_four_pow L)
  omega
end FiveChargePrimorial



/- The product of all odd half-shifts forces an exponentially large nonseed support prime. -/
namespace SevenUniversalLargePrime
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow S_sq)

theorem large {t : ℕ} {Q : Finset ℕ} (ht : 16≤t)
    (qp : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^(2^t)+1)*256*(∏q∈Q,(q+1))=2^(2^t+1)*243*(∏q∈Q,q)) :
    let F:=2^(2^t)+1
    ∃ s ∈ Q, (2 ^ (t - 2) < s) ∧ (¬ s ∣ F) ∧ ∃ r ∈ F.primeFactors, s ∣ r + 1 := by
  classical
  intro F
  have no2 : ¬2∣F := by
    have d : 2∣2^(2^t) := dvd_pow_self 2 (by positivity)
    dsimp [F]; omega
  have no3 : ¬3∣F := by
    have ev : Even (2^t) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    obtain ⟨k,hk⟩:=ev
    have m : F%3=2 := by dsimp [F]; rw [hk,←two_mul,pow_mul,Nat.add_mod,Nat.pow_mod]; norm_num
    omega
  obtain ⟨closed,seed,uni,noRoot,sq,sqShift,_⟩:=facts (fun p h => ⟨(qp p h).1,(qp p h).2.1⟩)
    (prime_dvd_prime_pow (e:=5) Nat.prime_three) E
  have one (q : ℕ) (p : q.Prime) (rd : q∣F) : q∈Q ∧ ¬q*q∣F := by
    have n2 : q≠2 := fun e => no2 (e ▸ rd)
    have n3 : q≠3 := fun e => no3 (e ▸ rd)
    have off : q∉({3}:Finset ℕ) := by simpa using n3
    exact ⟨seed q p n2 off rd,sq q p n2 off⟩
  have sf : Squarefree F := Nat.squarefree_iff_prime_squarefree.mpr (fun q hp bad =>
    (one q hp ((dvd_mul_right q q).trans bad)).2 bad)

  let R:=F.primeFactors
  let f (r : ℕ) := (r+1)/2
  let M:=∏r∈R,f r
  let L:=2^(t-2)
  have mem (r : ℕ) (h : r∈R) : r∈Q :=
    (one r (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)).1
  have shape (r : ℕ) (h : r∈R) : r+1=2*f r ∧ ¬2∣f r := by
    obtain ⟨rp,rd,_⟩:=Nat.mem_primeFactors.mp h
    obtain ⟨k,hk⟩:=Nat.fermat_primeFactors_one_lt t r (by omega) rp rd
    have four : 4∣2^(t+2) := pow_dvd_pow 2 (by omega : 2≤t+2)
    have multiple : 4∣k*2^(t+2) := dvd_mul_of_dvd_right four k
    dsimp [f]; omega
  have lift (r : ℕ) (h : r∈R) : f r∣r+1 := (shape r h).1 ▸ dvd_mul_left _ 2
  have nod : ¬2∣M := by
    intro d
    obtain ⟨r,h,dr⟩:=(Nat.prime_two.prime.dvd_finsetProd_iff f).mp d
    exact (shape r h).2 dr
  have shiftprod : M∣∏q∈Q,(q+1) := by
    exact (Finset.prod_dvd_prod_of_dvd f (fun r => r+1) lift).trans
      (Finset.prod_dvd_prod_of_subset R Q (fun q => q+1) mem)
  have left : M∣F*256*∏q∈Q,(q+1) := dvd_mul_of_dvd_right shiftprod _
  have cap : ¬729∣M := by
    intro v
    have total := v.trans left
    change 729∣(2^(2^t)+1)*256*∏q∈Q,(q+1) at total
    rw [E] at total
    have eq : 2^(2^t+1)*243*(∏q∈Q,q)=243*(2^(2^t+1)*(∏q∈Q,q)) := by ring
    rw [eq] at total
    change 243 * 3 ∣ 243 * (2^(2^t+1)*(∏q∈Q,q)) at total
    have d:=Nat.dvd_of_mul_dvd_mul_left (by decide : 0<243) total
    rcases Nat.prime_three.dvd_mul.mp d with two|sup
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow two)
    · obtain ⟨q,h,dq⟩:=(Nat.prime_three.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp sup
      exact (qp q h).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (qp q h).1).mp dq).symm
  have simple (p : ℕ) (hp : p.Prime) (big : 3<p) : ¬p*p∣M := fun d =>
    S_sq (fun q h => ⟨(qp q h).1,(qp q h).2.1⟩)
      (prime_dvd_prime_pow (e:=5) Nat.prime_three) E hp (by omega) (by simp; omega) (d.trans left)
  have prodR : (∏r∈R,r)=F := Nat.prod_primeFactors_of_squarefree sf
  have nonempty : R.Nonempty := by
    by_contra! empty
    rw [empty] at prodR
    simp [F] at prodR
  have prodBound : 6561*F≤M*M := by
    have le (r : ℕ) (h : r∈R) : 6561*r ≤ f r * f r := by
      have rp:=Nat.prime_of_mem_primeFactors h
      obtain ⟨k,hk⟩:=Nat.fermat_primeFactors_one_lt t r (by omega) rp (Nat.dvd_of_mem_primeFactors h)
      have pos : 0<k := by
        by_contra! z
        have ek : k=0 := by omega
        simp [ek] at hk
        exact rp.ne_one hk
      have lhs:=Nat.le_mul_of_pos_left (2^(t+2)) pos
      have floor : 2^16≤2^(t+2) := Nat.pow_le_pow_right (by decide) (by omega)
      have shape':=(shape r h).1
      have lo : 13122≤f r := by omega
      have ar:=Nat.mul_le_mul_right (f r) lo
      omega
    have bound:=Finset.prod_le_prod' le
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,prodR] at bound
    have coeff : 6561≤6561^R.card := by
      simpa using (Nat.pow_le_pow_right (by decide : 0<6561) (Finset.card_pos.mpr nonempty) : 6561^1≤6561^R.card)
    exact (Nat.mul_le_mul_right F coeff).trans bound
  have exactPow : (16:ℕ)^L=2^(2^t) := by
    dsimp [L];rw [show (16:ℕ)=2^4 by decide,←pow_mul]
    congr 1
    conv_rhs => rw [show t=(t-2)+2 by omega,pow_add]
    ring
  have mass : 81*4^L<M := by
    by_contra! small
    have h:=Nat.mul_self_le_mul_self small
    have ep : (4:ℕ)^L*4^L=16^L := by rw [←mul_pow]; rfl
    have bound : M*M≤6561*16^L := by nlinarith only [h,ep]
    rw [exactPow] at bound
    dsimp [F] at prodBound
    omega
  have cut : 3≤L := by
    have le : 2^2≤2^(t-2) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [L]; omega
  obtain ⟨s,sp,g,sd⟩:=FiveChargePrimorial.large cut
    (fun d => nod ((by decide : 2∣4).trans d)) cap simple mass
  obtain ⟨r,hr,d⟩:=(sp.prime.dvd_finsetProd_iff f).mp sd
  have shift:=d.trans (lift r hr)
  have off : s∉({3}:Finset ℕ) := by simp;omega
  exact ⟨s,closed s sp (by omega) off r (mem r hr) shift,g,
    fun bad => noRoot s sp (by omega) off bad r (mem r hr) shift,r,hr,shift⟩
end SevenUniversalLargePrime




/- Uniform level bounds are equivalent to uniform bounds on the nonseed primes
that occur in successors of seed primes, for any family of balanced configurations. -/
namespace SevenSuccessorEquivalence

theorem equivalence (family : ℕ → Finset ℕ → Prop)
    (valid : ∀t Q, family t Q → 16≤t ∧ (∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3) ∧
      (2^(2^t)+1)*256*(∏q∈Q,(q+1))=2^(2^t+1)*243*(∏q∈Q,q)) :
    (∃B : ℕ, ∀t Q,family t Q → t≤B) ↔
      (∃K : ℕ, ∀t Q,family t Q → let F:=2^(2^t)+1
        ∀s∈Q, (¬s∣F) → (∃r∈F.primeFactors,s∣r+1) → s≤K) := by
  constructor
  · rintro ⟨B,h⟩
    refine ⟨2^(2^B)+2,?_⟩
    intro t Q m F s hs off source
    obtain ⟨r,hr,rd⟩:=source
    have lev:=h t Q m
    have a:=Nat.pow_le_pow_right (by decide : 0<2) lev
    have cmp:=Nat.pow_le_pow_right (by decide : 0<2) a
    have p : 0<F := by dsimp [F];positivity
    have one:=Nat.le_of_dvd p (Nat.dvd_of_mem_primeFactors hr)
    have two:=Nat.le_of_dvd (Nat.succ_pos r) rd
    dsimp [F] at one
    omega
  · rintro ⟨K,h⟩
    refine ⟨K+2,?_⟩
    intro t Q m
    obtain ⟨ht,qp,E⟩:=valid t Q m
    obtain ⟨s,hs,low,off,source⟩:=SevenUniversalLargePrime.large ht qp E
    have high:=h t Q m s hs off source
    have le:=Nat.lt_two_pow_self (n:=t-2)
    omega

end SevenSuccessorEquivalence
