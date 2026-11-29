import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-! At most four distinct primes divide an odd exponent in the descended seventh-power balance. Credit: @ryansolves. The proof uses the event divisor-forest identities and Mathlib quadratic reciprocity. -/

/- Every large prime divisor of a prime binary seed is 1 modulo twice the exponent. -/
namespace OddPrimeRoots
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3 three_dvd_two_pow_add_one)

theorem progression {p r : ℕ} (pp : p.Prime) (po : Odd p) (rp : r.Prime) (rl : 3<r)
    (dvd : r∣2^p+1) : 2*p∣r-1 ∧ 2*p+1≤r := by
  letI : Fact r.Prime := ⟨rp⟩
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  push_cast at zero
  have minus : (2:ZMod r)^p = -1 := eq_neg_of_add_eq_zero_left zero
  have power : (4:ZMod r)^p=1 := by
    rw [show (4:ZMod r)=2*2 by norm_num,mul_pow,minus]
    ring
  have dv := orderOf_dvd_of_pow_eq_one power
  have ord : orderOf (4:ZMod r)=p := by
    rcases (Nat.dvd_prime pp).mp dv with one|eq
    · have h := orderOf_eq_one_iff.mp one
      have c : (3:ZMod r)=0 := by linear_combination h
      have dr : r∣3 := (ZMod.natCast_eq_zero_iff 3 r).mp (by simpa using c)
      have := Nat.le_of_dvd (by decide : 0<3) dr
      omega
    · exact eq
  have nonzero : (4:ZMod r)≠0 := by
    intro h
    rw [h,zero_pow pp.ne_zero] at power
    exact zero_ne_one power
  have dp : p∣r-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one nonzero
  have ro:=Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
  have cop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.odd_iff.mp po; omega)
  have both:=cop.mul_dvd_of_dvd_of_dvd (by omega : 2∣r-1) dp
  have lo:=Nat.le_of_dvd (by omega : 0<r-1) both
  exact ⟨both,by omega⟩

theorem payer {p : ℕ} (pp : p.Prime) (po : Odd p) (res : p%6=5) :
    ∃ r∈(2^p+1).primeFactors.filter (3<·), r%3=2 ∧ 2*p+1≤r := by
  have period : 2^p%9=5 := by
    conv_lhs => rw [←Nat.mod_add_div p 6,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (2^6),res]
    norm_num
  obtain ⟨m,hm⟩:=three_dvd_two_pow_add_one (Nat.odd_iff.mp po)
  have ss : (2^p+1)%9=6 := by rw [Nat.add_mod,period]
  have rd : m%3=2 := by omega
  obtain ⟨r,rp,rm,r3⟩:=exists_prime_mod3 _ rd
  have dr : r∣2^p+1 := hm ▸ dvd_mul_of_dvd_right rm 3
  have two : ¬2∣2^p+1 := by have h : 2∣2^p := dvd_pow_self 2 pp.ne_zero; omega
  have rl : 3<r := by
    have := rp.two_le
    by_contra! h
    have e : r=2 := by omega
    exact two (e ▸ dr)
  exact ⟨r,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,dr,by positivity⟩,rl⟩,
    r3,(progression pp po rp rl dr).2⟩

end OddPrimeRoots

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

/- In the prime-seed case with no ternary-paying root, a root has an immediate successor that pays. -/
namespace OddPrimeSuccessor
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (three_dvd_two_pow_add_one exists_prime_mod3)

theorem forced {p : ℕ} (po : Odd p) (big : 3≤p) (res : p%6=1)
    (good : ∀r : ℕ, r.Prime → 3<r → r∣2^p+1 → r%3=1) :
    ∃r s : ℕ, r.Prime ∧ 3<r ∧ r∣2^p+1 ∧ r%24=19 ∧
      s.Prime ∧ 3<s ∧ s∣(r+1)/4 ∧ s%3=2 := by
  obtain ⟨m,hm⟩:=three_dvd_two_pow_add_one (Nat.odd_iff.mp po)
  have period : 2^p%9=2 := by
    conv_lhs => rw [←Nat.mod_add_div p 6,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (2^6),res]
    norm_num
  have rem : (2^p+1)%9=3 := by rw [Nat.add_mod,period]
  have mr : m%3=1 := by omega
  have dv8 : 8∣2^p := pow_dvd_pow 2 big
  have m8 : m%8=3 := by omega
  have root : ∃r : ℕ, r.Prime ∧ 3<r ∧ r∣2^p+1 ∧ r%8=3 := by
    by_contra! no
    have one (L : List ℕ) (h : ∀ q∈L, q%8=1) : L.prod%8=1 := by
      induction L with
      | nil => decide
      | cons x xs ih =>
        rw [List.prod_cons,Nat.mul_mod,h x (by simp),ih (fun q hq => h q (by simp [hq]))]
    have h:=one m.primeFactorsList (fun q hq => by
      obtain ⟨pr,d⟩:=(Nat.mem_primeFactorsList (by omega : m≠0)).mp hq
      have ds : q∣2^p+1 := hm ▸ dvd_mul_of_dvd_right d 3
      have l : 3<q := by
        have := pr.two_le
        by_contra! small
        rcases (show q=2 ∨ q=3 by omega) with rfl|rfl <;> omega
      exact (OddPrimeEight.classes po pr l ds).resolve_right (no q pr l ds))
    rw [Nat.prod_primeFactorsList (by omega : m≠0)] at h
    omega
  obtain ⟨r,rp,rl,rd,r8⟩:=root
  have r3:=good r rp rl rd
  have eq8:=Nat.mod_mod_of_dvd r (by decide : 8∣24)
  have eq3:=Nat.mod_mod_of_dvd r (by decide : 3∣24)
  have table : ∀ x : Fin 24, x.val%8=3 → x.val%3=1 → x.val=19 := by decide
  have r24:=table ⟨r%24,Nat.mod_lt _ (by decide)⟩ (eq8.trans r8) (eq3.trans r3)
  change r%24=19 at r24
  have qr : (r+1)/4%3=2 := by omega
  obtain ⟨s,sp,sd,s3⟩:=exists_prime_mod3 _ qr
  have sl : 3<s := by
    have := sp.two_le
    by_contra! h
    have e : s=2 := by omega
    subst s
    omega
  exact ⟨r,s,rp,rl,rd,r24,sp,sl,sd,s3⟩

end OddPrimeSuccessor

/- Every prime divisor above three of an odd binary exponent uses a distinct factor of three in the shifts. -/
namespace SevenMersenneCharge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow three_dvd_two_pow_add_one)

private theorem order {r p : ℕ} (rp : r.Prime) (rl : 3<r) (pp : p.Prime) (rd : r∣2^p+1) :
    orderOf (4:ZMod r)=p := by
  letI : Fact r.Prime := ⟨rp⟩
  have zero:=(ZMod.natCast_eq_zero_iff _ _).mpr rd
  push_cast at zero
  have minus : (2:ZMod r)^p = -1 := eq_neg_of_add_eq_zero_left zero
  have power : (4:ZMod r)^p=1 := by
    rw [show (4:ZMod r)=2*2 by norm_num,mul_pow,minus]; ring
  rcases (Nat.dvd_prime pp).mp (orderOf_dvd_of_pow_eq_one power) with one|eq
  · have h:=orderOf_eq_one_iff.mp one
    have c : (3:ZMod r)=0 := by linear_combination h
    have d:=(ZMod.natCast_eq_zero_iff 3 r).mp (by simpa using c)
    have := Nat.le_of_dvd (by decide : 0<3) d
    omega
  · exact eq

theorem allocation {M : ℕ} {P : Finset ℕ} (mo : Odd M)
    (qp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠3)
    (D : (2^M+1)*256*(∏p∈P,(p+1))=2^(M+1)*243*(∏p∈P,p)) :
    (M.primeFactors.erase 3).card≤(P.filter (fun s => 3∣s+1)).card := by
  classical
  obtain ⟨close,seed,unique,sep,_⟩:=facts (fun q h => ⟨(qp q h).1,(qp q h).2.1⟩)
    (prime_dvd_prime_pow (e:=5) Nat.prime_three) D
  let A:=M.primeFactors.erase 3
  let T:=P.filter (fun s => 3∣s+1)
  have off {s : ℕ} (h : 3<s) : s∉({3}:Finset ℕ) := by simp; omega
  have witness (p : ℕ) (hp : p∈A) : ∃r : ℕ, ∃s : ℕ,
      r∈P ∧ r∣2^M+1 ∧ orderOf (4:ZMod r)=p ∧ s∈T ∧ (s=r ∨ s∣r+1) := by
    obtain ⟨ne,hm⟩:=Finset.mem_erase.mp hp
    obtain ⟨pp,pd,_⟩:=Nat.mem_primeFactors.mp hm
    have po:=Odd.of_dvd_nat mo pd
    have pl : 3<p := by have := Nat.odd_iff.mp po; have := pp.two_le; omega
    obtain ⟨k,hk⟩:=pd
    have ko:=Odd.of_dvd_nat mo (hk ▸ dvd_mul_left k p)
    have lift : 2^p+1∣2^M+1 := by rw [hk,pow_mul]; simpa using ko.nat_add_dvd_pow_add_pow (2^p) 1
    by_cases pay : ∃r : ℕ,r.Prime ∧ 3<r ∧ r∣2^p+1 ∧ r%3=2
    · obtain ⟨r,rp,rl,rd,rm⟩:=pay
      have ds:=rd.trans lift
      have hr:=seed r rp (by omega) (off rl) ds
      exact ⟨r,r,hr,ds,order rp rl pp rd,Finset.mem_filter.mpr ⟨hr,by omega⟩,Or.inl rfl⟩
    have res (r : ℕ) (rp : r.Prime) (rl : 3<r) (rd : r∣2^p+1) : r%3=1 := by
      have n3 : ¬3∣r := fun h => (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp h; omega)
      by_contra! fail
      exact pay ⟨r,rp,rl,rd,by omega⟩
    have rem : p%6=1 := by
      have n3 : ¬3∣p := fun h => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h).symm
      have table : ∀x : Fin 6, x.val%2=1 → x.val%3≠0 → x.val=1 ∨ x.val=5 := by decide
      have a:=(Nat.mod_mod_of_dvd p (by decide : 2∣6)).trans (Nat.odd_iff.mp po)
      have b:=Nat.mod_mod_of_dvd p (by decide : 3∣6)
      rcases table ⟨p%6,Nat.mod_lt _ (by decide)⟩ a (by dsimp; omega) with yes|no
      · exact yes
      obtain ⟨r,hm,rm,_⟩:=OddPrimeRoots.payer pp po no
      obtain ⟨fac,rl⟩:=Finset.mem_filter.mp hm
      exact False.elim (pay ⟨r,Nat.prime_of_mem_primeFactors fac,rl,Nat.dvd_of_mem_primeFactors fac,rm⟩)
    obtain ⟨r,s,rp,rl,rd,r24,sp,sl,sd,s3⟩:=OddPrimeSuccessor.forced po pl.le rem res
    have ds:=rd.trans lift
    have hr:=seed r rp (by omega) (off rl) ds
    have dv:=sd.trans (Nat.div_dvd_of_dvd (by omega : 4∣r+1))
    have sm:=close s sp (by omega) (off sl) r hr dv
    exact ⟨r,s,hr,ds,order rp rl pp rd,Finset.mem_filter.mpr ⟨sm,by omega⟩,Or.inr dv⟩
  choose r s hm hd ho hs how using witness
  let f (p : ℕ) := if h : p∈A then s p h else 0
  change A.card≤T.card
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    change p∈A at hp
    change f p∈T
    simpa only [f,dif_pos hp] using hs p hp
  · intro p hp q hq eq
    change p∈A at hp
    change q∈A at hq
    change f p=f q at eq
    simp only [f,dif_pos hp,dif_pos hq] at eq
    have mem:=(Finset.mem_filter.mp (hs p hp)).1
    obtain ⟨sp,s2,s3⟩:=qp _ mem
    have so : s p hp∉({3}:Finset ℕ) := by simpa using s3
    have same : r p hp=r q hq := by
      rcases how p hp with direct|next <;> rcases how q hq with direct'|next'
      · exact direct.symm.trans (eq.trans direct')
      · exact False.elim (sep _ sp s2 so (direct ▸ hd p hp) _ (hm q hq) (eq ▸ next'))
      · exact False.elim (sep _ sp s2 so ((eq.trans direct') ▸ hd q hq) _ (hm p hp) next)
      · exact unique _ sp s2 so _ (hm p hp) _ (hm q hq) next (eq ▸ next')
    exact (ho p hp).symm.trans ((congrArg (fun z : ℕ => orderOf (4:ZMod z)) same).trans (ho q hq))
end SevenMersenneCharge

/- Each distinct prime taken from the binary seed or from a shifted factor consumes one indivisible copy of three. -/
namespace SevenMersenneBudget
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (three_dvd_two_pow_add_one)

theorem limit {M : ℕ} {P : Finset ℕ} (mo : Odd M)
    (qp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠3)
    (D : (2^M+1)*256*(∏p∈P,(p+1))=2^(M+1)*243*(∏p∈P,p)) :
    let T:=P.filter (fun s => 3∣s+1)
    T.card≤4 ∧ (3∣M → T.card≤3) := by
  intro T
  have paid : 3^T.card∣∏q∈P,(q+1) := by
    have v : 3^T.card∣∏q∈T,(q+1) := by
      rw [←Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q h => (Finset.mem_filter.mp h).2
    exact v.trans (Finset.prod_dvd_prod_of_subset T P _ (Finset.filter_subset _ _))
  have no : ¬3^6∣(2^M+1)*256*(∏q∈P,(q+1)) := by
    intro h
    rw [D] at h
    have scale : 3^5*3∣3^5*(2^(M+1)*(∏q∈P,q)) := by convert h using 1 <;> ring
    have third:=Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3^5) scale
    rcases Nat.prime_three.dvd_mul.mp third with two|p
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow two)
    obtain ⟨q,hq,div⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp p
    exact (qp q hq).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (qp q hq).1).mp div).symm
  constructor
  · by_contra! fail
    apply no
    rw [show (3:ℕ)^6=3*3^5 by decide]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left (three_dvd_two_pow_add_one (Nat.odd_iff.mp mo)) _)
      ((pow_dvd_pow 3 (by omega : 5≤T.card)).trans paid)
  · intro dm
    obtain ⟨k,hk⟩:=dm
    have ko:=Odd.of_dvd_nat mo (hk ▸ dvd_mul_left k 3)
    have nine : 9∣2^M+1 := by
      rw [hk,pow_mul]
      simpa only [show (2:ℕ)^3=8 by decide,show (8:ℕ)+1=9 by decide,one_pow] using ko.nat_add_dvd_pow_add_pow (8:ℕ) 1
    by_contra! fail
    apply no
    rw [show (3:ℕ)^6=9*3^4 by decide]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left nine _) ((pow_dvd_pow 3 (by omega : 4≤T.card)).trans paid)
end SevenMersenneBudget

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro M P mo qp D
  have alloc:=SevenMersenneCharge.allocation mo qp D
  have lim:=SevenMersenneBudget.limit mo qp D
  by_cases h : 3∈M.primeFactors
  · have plus:=Finset.card_erase_add_one h
    have strict:=lim.2 (Nat.dvd_of_mem_primeFactors h)
    omega
  · rw [Finset.erase_eq_of_notMem h] at alloc
    exact alloc.trans lim.1
