import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib
/-! In the exponent-eleven event problem, a binary exponent twice a prime p > 5
forces two different simple prime divisors congruent to one modulo 4p. When
p is five or seven modulo eight, the seed supplies two such divisors whose
successors are both multiples of three. The proof factors 4^p+1 using the
Sophie Germain identity and bounds its 5-adic valuation.

The unitary-perfect identity is the event's registered root lemma. The
existence of a prime divisor two modulo three is also reused from the registered
ancestor. These are necessary conditions for the remaining exponent case.
-/

/-! The two coprime Aurifeuillean factors each supply a large prime for an exponent twice an odd prime. -/
namespace ElevenTwicePrime

theorem notTwentyFive {p : ℕ} (pp : p.Prime) (big : 5<p) : ¬25∣4^p+1 := by
  have po := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have no : ¬5∣p := fun h => (show p≠5 by omega) ((pp.dvd_iff_eq (by decide : 5≠1)).mp h)
  have res : p%10=1 ∨ p%10=3 ∨ p%10=7 ∨ p%10=9 := by omega
  have mod : 4^p%25=4^(p%10)%25 := by
    conv_lhs => rw [←Nat.mod_add_div p 10,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (4^10)]
    norm_num
  intro bad
  have z:=Nat.mod_eq_zero_of_dvd bad
  rw [Nat.add_mod,mod] at z
  rcases res with h|h|h|h <;> norm_num [h] at z

private theorem root {A N : ℕ} (large : 5<A) (div : A∣N) (avoid : ¬25∣N) :
    ∃r : ℕ,r.Prime ∧ r∣A ∧ r≠5 := by
  by_cases h : 5∣A
  · obtain ⟨k,hk⟩ := h
    have gt : 1<k := by omega
    obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd (by omega : k≠1)
    refine ⟨r,rp,hk ▸ dvd_mul_of_dvd_right rd 5,?_⟩
    rintro rfl
    apply avoid
    exact (show 25∣A by rw [hk]; exact Nat.mul_dvd_mul_left 5 rd).trans div
  · obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd (by omega : A≠1)
    exact ⟨r,rp,rd,fun e => h (e ▸ rd)⟩

theorem twoRoots {p : ℕ} (pp : p.Prime) (big : 5<p) :
    ∃r s : ℕ,r.Prime ∧ s.Prime ∧ r≠s ∧ r≠5 ∧ s≠5 ∧ r∣4^p+1 ∧ s∣4^p+1 := by
  obtain ⟨k,hk⟩ := pp.odd_of_ne_two (by omega)
  have pk : p=2*k+1 := by omega
  let x : ℕ := 2^k
  have xb : 4≤x := by
    change 2^2≤2^k
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let A := 2*x*x+1-2*x
  let B := 2*x*x+1+2*x
  have sq : x≤x*x := Nat.le_mul_self _
  have le : 2*x≤2*x*x+1 := by nlinarith only [sq]
  have aeq : A+2*x=2*x*x+1 := Nat.sub_add_cancel le
  have boundA : 5<A := by nlinarith only [aeq,xb,Nat.mul_self_le_mul_self xb]
  have boundB : 5<B := by dsimp [B]; nlinarith only [xb,Nat.mul_self_le_mul_self xb]
  have total : A*B=4^p+1 := by
    have pow : 4^p=4*x^4 := by
      rw [pk,pow_succ,pow_mul,show 4^2=2^4 by decide]
      dsimp [x]
      calc
        (2^4)^k*4 = (2:ℕ)^(4*k)*4 := by rw [pow_mul]
        _ = 4*(2^k)^4 := by rw [←pow_mul,Nat.mul_comm k 4,Nat.mul_comm 4 (2^(4*k))]
    rw [pow]
    dsimp [B]
    nlinarith only [congrArg (fun v : ℕ => v*(2*x*x+1+2*x)) aeq]
  have da : A∣4^p+1 := total ▸ dvd_mul_right A B
  have db : B∣4^p+1 := total ▸ dvd_mul_left B A
  obtain ⟨r,rp,ra,r5⟩ := root boundA da (notTwentyFive pp big)
  obtain ⟨s,sp,sb,s5⟩ := root boundB db (notTwentyFive pp big)
  refine ⟨r,s,rp,sp,?_,r5,s5,ra.trans da,sb.trans db⟩
  rintro rfl
  have diff : B=A+4*x := by dsimp [B]; omega
  have rd : r∣4*x := (Nat.dvd_add_iff_right ra).mpr (diff ▸ sb)
  have r2 : r=2 := by
    rcases rp.dvd_mul.mp rd with f|f
    · have dv := rp.dvd_of_dvd_pow (show r∣2^2 from f)
      exact (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv
    · exact (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow f)
  have even : 2∣4^p := (by decide : 2∣4).trans (dvd_pow_self 4 pp.ne_zero)
  have odd : 2∣4^p+1 := r2 ▸ ra.trans da
  omega

end ElevenTwicePrime

namespace ElevenTwiceProgression

theorem growth {p r : ℕ} (pp : p.Prime) (big : 5<p) (rp : r.Prime) (r5 : r≠5)
    (d : r∣4^p+1) : 4*p∣r-1 ∧ 4*p+1≤r := by
  letI : Fact r.Prime := ⟨rp⟩
  have po := pp.odd_of_ne_two (by omega)
  have even : 2∣4^p := (by decide : 2∣4).trans (dvd_pow_self 4 pp.ne_zero)
  have r2 : r≠2 := by rintro rfl; omega
  have r3 : r≠3 := by
    rintro rfl
    have bad := Nat.mod_eq_zero_of_dvd d
    rw [Nat.add_mod,Nat.pow_mod 4] at bad
    norm_num at bad
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at zero
  have minus : (4:ZMod r)^p = -1 := eq_neg_of_add_eq_zero_left zero
  have pw : (16:ZMod r)^p=1 := by
    rw [show (16:ZMod r)=4*4 by norm_num,mul_pow,minus]
    ring
  have ord : orderOf (16:ZMod r)=p := by
    rcases (Nat.dvd_prime pp).mp (orderOf_dvd_of_pow_eq_one pw) with one|eq
    · have h:=orderOf_eq_one_iff.mp one
      have z : (15:ZMod r)=0 := by linear_combination h
      have rd := (ZMod.natCast_eq_zero_iff 15 r).mp (by simpa using z)
      rcases rp.dvd_mul.mp (show r∣3*5 from rd) with d3|d5
      · exact (r3 ((Nat.prime_dvd_prime_iff_eq rp (by decide)).mp d3)).elim
      · exact (r5 ((Nat.prime_dvd_prime_iff_eq rp (by decide)).mp d5)).elim
    · exact eq
  have nz : (16:ZMod r)≠0 := by intro z; rw [z,zero_pow pp.ne_zero] at pw; exact zero_ne_one pw
  have dp : p∣r-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one nz
  have square : IsSquare (-1 : ZMod r) := by
    use (2:ZMod r)^p
    rw [←minus,←mul_pow]
    norm_num
  have four := (ZMod.exists_sq_eq_neg_one_iff (p:=r)).mp square
  have ro := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
  have co : Nat.Coprime 4 p := pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) |>.symm
  have both := co.mul_dvd_of_dvd_of_dvd (by omega : 4∣r-1) dp
  have pos := rp.two_le
  have le := Nat.le_of_dvd (by omega : 0<r-1) both
  exact ⟨both,by omega⟩

theorem distinct_large {p : ℕ} (pp : p.Prime) (big : 5<p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r≠s ∧ r∣4^p+1 ∧ s∣4^p+1 ∧
      4*p ∣ r-1 ∧ 4*p ∣ s-1 ∧ 4*p+1 ≤ r ∧ 4*p+1 ≤ s := by
  obtain ⟨r,s,rp,sp,ne,r5,s5,rd,sd⟩ := ElevenTwicePrime.twoRoots pp big
  have a:=growth pp big rp r5 rd
  have b:=growth pp big sp s5 sd
  exact ⟨r,s,rp,sp,ne,rd,sd,a.1,b.1,a.2,b.2⟩
end ElevenTwiceProgression

namespace ElevenTwiceActual
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

theorem two_large_simple {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime)
    (big : 5<p) (exp : n.factorization 2=2*p)
    (core : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r≠s ∧ r∣n ∧ s∣n ∧ ¬r^2∣n ∧ ¬s^2∣n ∧
      4*p ∣ r-1 ∧ 4*p ∣ s-1 ∧ 4*p+1 ≤ r ∧ 4*p+1 ≤ s := by
  have two : 2∈n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    exact ⟨Nat.prime_two,(Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega),hn.2.ne'⟩
  have seed : 4^p+1∣2*n := by
    rw [←prod_eq_two_mul hn]
    have h:=Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) two
    rw [exp,pow_mul,show (2:ℕ)^2=4 by decide,Nat.add_comm 1] at h
    exact h
  have inN (q : ℕ) (qp : q.Prime) (lo : 4*p+1≤q) (d : q∣4^p+1) : q∣n ∧ ¬q^2∣n := by
    constructor
    · rcases qp.dvd_mul.mp (d.trans seed) with h|h
      · have le := Nat.le_of_dvd (by decide : 0<2) h
        omega
      · exact h
    · intro sq
      have eq := (core q).mp ⟨qp,by omega,sq⟩
      omega
  obtain ⟨r,s,rp,sp,ne,rd,sd,rm,sm,rl,sl⟩ := ElevenTwiceProgression.distinct_large pp big
  have R:=inN r rp rl rd
  have S:=inN s sp sl sd
  exact ⟨r,s,rp,sp,ne,R.1,S.1,R.2,S.2,rm,sm,rl,sl⟩
end ElevenTwiceActual

/-! Two different large seed primes both pay ternary factors in the classes five and seven modulo eight. -/
namespace ElevenTwiceTernary
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3)
private theorem paying {F N : ℕ} (dvd : F∣N) (avoid : ¬25∣N)
    (res : F%15=8 ∨ F%15=11 ∨ F%15=10) : ∃r : ℕ,r.Prime ∧ r∣F ∧ r≠5 ∧ r%3=2 := by
  by_cases h : F%15=10
  · obtain ⟨r,rp,rd,r3⟩ := exists_prime_mod3 (F/5) (by omega)
    have fac : F=5*(F/5) := by omega
    refine ⟨r,rp,fac ▸ dvd_mul_of_dvd_right rd 5,?_,r3⟩
    rintro rfl
    apply avoid
    have both : 25∣5*(F/5) := Nat.mul_dvd_mul_left 5 rd
    rw [←fac] at both
    exact both.trans dvd
  · obtain ⟨r,rp,rd,r3⟩ := exists_prime_mod3 F (by omega)
    exact ⟨r,rp,rd,by rintro rfl; omega,r3⟩

theorem payers {p : ℕ} (pp : p.Prime) (big : 5<p) (res : p%8=5 ∨ p%8=7) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r≠s ∧ r∣4^p+1 ∧ s∣4^p+1 ∧
      r%3=2 ∧ s%3=2 ∧ 4*p ∣ r-1 ∧ 4*p ∣ s-1 := by
  obtain ⟨k,hk⟩ := pp.odd_of_ne_two (by omega)
  have pk : p=2*k+1 := by omega
  let x : ℕ := 2^k
  have xb : 4≤x := by
    change 2^2≤2^k
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let A := 2*x*x+1-2*x
  let B := 2*x*x+1+2*x
  have sq : x≤x*x := Nat.le_mul_self _
  have le : 2*x≤2*x*x+1 := by nlinarith only [sq]
  have aeq : A+2*x=2*x*x+1 := Nat.sub_add_cancel le
  have boundA : 5<A := by nlinarith only [aeq,xb,Nat.mul_self_le_mul_self xb]
  have boundB : 5<B := by dsimp [B]; nlinarith only [xb,Nat.mul_self_le_mul_self xb]
  have total : A*B=4^p+1 := by
    have pow : 4^p=4*x^4 := by
      rw [pk,pow_succ,pow_mul,show 4^2=2^4 by decide]
      dsimp [x]
      calc
        (2^4)^k*4 = (2:ℕ)^(4*k)*4 := by rw [pow_mul]
        _ = 4*(2^k)^4 := by rw [←pow_mul,Nat.mul_comm k 4,Nat.mul_comm 4 (2^(4*k))]
    rw [pow]
    dsimp [B]
    nlinarith only [congrArg (fun v : ℕ => v*(2*x*x+1+2*x)) aeq]
  have xr : x%15=4 ∨ x%15=8 := by
    have period : (2:ℕ)^k%15=2^(k%4)%15 := by
      conv_lhs => rw [←Nat.mod_add_div k 4,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (2^4)]
      norm_num
    have rem : k%4=2 ∨ k%4=3 := by omega
    change 2^k%15=4 ∨ 2^k%15=8
    rw [period]
    rcases rem with h|h <;> norm_num [h]
  have congr (v : ℕ) (h : x ≡ v [MOD 15]) :
      2*x ≡ 2*v [MOD 15] ∧ 2*x*x+1 ≡ 2*v*v+1 [MOD 15] := by
    have t := (Nat.ModEq.refl (n:=15) 2).mul h
    exact ⟨t,(t.mul h).add (Nat.ModEq.refl 1)⟩
  have residues : (A%15=10 ∧ B%15=11) ∨ (A%15=8 ∧ B%15=10) := by
    have m:=congrArg (fun v : ℕ => v%15) aeq
    change (A+2*x)%15=(2*x*x+1)%15 at m
    rw [Nat.add_mod A] at m
    have plus : B%15=((2*x*x+1)%15+(2*x)%15)%15 := Nat.add_mod _ _ _
    rcases xr with h|h
    · obtain ⟨one,two⟩:=congr 4 h
      change (2*x)%15=8 at one
      change (2*x*x+1)%15=3 at two
      omega
    · obtain ⟨one,two⟩:=congr 8 h
      change (2*x)%15=1 at one
      change (2*x*x+1)%15=9 at two
      omega
  have da : A∣4^p+1 := total ▸ dvd_mul_right A B
  have db : B∣4^p+1 := total ▸ dvd_mul_left B A
  obtain ⟨r,rp,ra,r5,r3⟩ := paying da (ElevenTwicePrime.notTwentyFive pp big) (by tauto)
  obtain ⟨s,sp,sb,s5,s3⟩ := paying db (ElevenTwicePrime.notTwentyFive pp big) (by tauto)
  have rd:=ra.trans da
  have sd:=sb.trans db
  refine ⟨r,s,rp,sp,?_,rd,sd,r3,s3,(ElevenTwiceProgression.growth pp big rp r5 rd).1,(ElevenTwiceProgression.growth pp big sp s5 sd).1⟩
  rintro rfl
  have diff : B=A+4*x := by dsimp [B]; omega
  have rd : r∣4*x := (Nat.dvd_add_iff_right ra).mpr (diff ▸ sb)
  have r2 : r=2 := by
    rcases rp.dvd_mul.mp rd with f|f
    · have dv := rp.dvd_of_dvd_pow (show r∣2^2 from f)
      exact (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv
    · exact (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow f)
  have even : 2∣4^p := (by decide : 2∣4).trans (dvd_pow_self 4 pp.ne_zero)
  have odd : 2∣4^p+1 := r2 ▸ ra.trans da
  omega

end ElevenTwiceTernary

/-! Two divisors of the precise cyclotomic value in the auxiliary even-exponent problem of arXiv:2605.20475. -/
namespace ElevenCyclotomic
open Polynomial

theorem identity {p : ℕ} (pp : p.Prime) (big : 5<p) :
    5*(cyclotomic (4*p) ℤ).eval 2=(4:ℤ)^p+1 := by
  have four : cyclotomic 4 ℤ=X^2+1 := by
    have h:=cyclotomic_expand_eq_cyclotomic Nat.prime_two (dvd_refl 2) ℤ
    simpa [cyclotomic_two,expand_X] using h.symm
  have h:=cyclotomic_expand_eq_cyclotomic_mul pp (Nat.not_dvd_of_pos_of_lt (by decide : 0<4) (by omega)) ℤ
  rw [four,map_add,map_pow,expand_X,map_one] at h
  have evaluated:=congrArg (fun f : Polynomial ℤ => f.eval 2) h
  simp only [eval_add,eval_pow,eval_X,eval_one,eval_mul] at evaluated
  rw [pow_right_comm (2:ℤ) p 2] at evaluated
  norm_num at evaluated
  linarith

theorem divides_value {p r : ℕ} (pp : p.Prime) (big : 5<p) (rp : r.Prime)
    (r5 : r≠5) (d : r∣4^p+1) : (r:ℤ)∣(cyclotomic (4*p) ℤ).eval 2 := by
  have z : (r:ℤ)∣(4:ℤ)^p+1 := by exact_mod_cast d
  rw [←identity pp big] at z
  rcases (Nat.prime_iff_prime_int.mp rp).dvd_mul.mp z with f|f
  · have n : r∣5 := by exact_mod_cast f
    exact (r5 ((Nat.prime_dvd_prime_iff_eq rp (by decide)).mp n)).elim
  · exact f

theorem divisors {p : ℕ} (pp : p.Prime) (big : 5<p) (res : p%8=5 ∨ p%8=7) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r≠s ∧ (r:ℤ)∣(cyclotomic (4*p) ℤ).eval 2 ∧
      (s:ℤ)∣(cyclotomic (4*p) ℤ).eval 2 ∧ r%3=2 ∧ s%3=2 ∧ 4*p ∣ r-1 ∧ 4*p ∣ s-1 := by
  obtain ⟨r,s,rp,sp,ne,rd,sd,r3,s3,rm,sm⟩ := ElevenTwiceTernary.payers pp big res
  have r5 : r≠5 := by rintro rfl; have := Nat.le_of_dvd (by decide : 0<5-1) rm; omega
  have s5 : s≠5 := by rintro rfl; have := Nat.le_of_dvd (by decide : 0<5-1) sm; omega
  exact ⟨r,s,rp,sp,ne,divides_value pp big rp r5 rd,divides_value pp big sp s5 sd,r3,s3,rm,sm⟩
end ElevenCyclotomic
