import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3_H3_R1

/-! Full proof of the individual-root ternary bound. The Graham estimate for the forced prime five is reused from the event proof by @studer and the divisor-forest contributors; the new finite certificate rules out an individual seed root with 81 dividing its successor. -/

namespace E1052DivisorForestFive

open Finset

private lemma small_roots : ∀ q : Fin 139, q.val.Prime → q.val ≠ 2 → q.val ≠ 5 → q.val ≠ 17 →
    3 ∣ q.val + 1 → (∀ r ∈ (q.val+1).primeFactors, r = 2 ∨ r = 3) →
    q.val = 11 ∨ q.val = 23 ∨ q.val = 47 ∨ q.val = 53 ∨ q.val = 71 ∨ q.val = 107 := by
  decide +kernel

private lemma regular_leaf {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h5 : q ≠ 5) (h17 : q ≠ 17)
    (h3 : 3 ∣ q+1) (hs : ∀ r ∈ (q+1).primeFactors, r = 2 ∨ r = 3)
    (a : q ≠ 11) (b : q ≠ 23) (c : q ≠ 47) :
    ((q:ℚ)+1)/(q-1:ℚ) ≤ (70/69:ℚ)^((q+1).factorization 3) := by
  by_cases hbig : 139 ≤ q
  · have hq' : (139:ℚ) ≤ q := by exact_mod_cast hbig
    have hv := (show Nat.Prime 3 by decide).factorization_pos_of_dvd (by omega) h3
    calc _ ≤ 70/69 := by apply (div_le_iff₀ (by linarith : (0:ℚ) < q-1)).mpr; linarith
         _ = (70/69:ℚ)^1 := by ring
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv
  · have h := small_roots ⟨q,by omega⟩ hq h2 h5 h17 h3 hs
    change q = 11 ∨ q = 23 ∨ q = 47 ∨ q = 53 ∨ q = 71 ∨ q = 107 at h
    rcases h with h | h | h | rfl | rfl | rfl
    · contradiction
    · contradiction
    · contradiction
    · decide +kernel
    · decide +kernel
    · decide +kernel

/-- The eight available factors of three pay for all non-Mersenne leaves. The
three small leaves have individual corrections to the common per-factor charge. -/
theorem three_leaf_bound (S : Finset ℕ)
    (roots : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 17 ∧ 3 ∣ q+1 ∧
      ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3)
    (budget : ∑ q ∈ S, (q+1).factorization 3 ≤ 8) :
    ∏ q ∈ S, (((q:ℚ)+1)/(q-1:ℚ)) ≤ (12/10:ℚ)*(24/22)*(48/46)*(70/69)^5 := by
  let t : ℚ := 70/69
  let v (q : ℕ) := (q+1).factorization 3
  let correction (p : ℕ) : ℚ := (((p:ℚ)+1)/(p-1:ℚ))/t
  have hunit : 1 ≤ t := by norm_num [t]
  have hfix : ∀ p ∈ ({11,23,47} : Finset ℕ), 1 ≤ correction p := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num [correction,t]
  have hq (q : ℕ) (hq : q ∈ S) : (((q:ℚ)+1)/(q-1:ℚ)) ≤
      t^(v q)*(if q=11 then correction 11 else 1)*(if q=23 then correction 23 else 1)*
        (if q=47 then correction 47 else 1) := by
    obtain ⟨hp,h2,h5,h17,h3,hs⟩ := roots q hq
    by_cases a : q=11
    · subst q; decide +kernel
    by_cases b : q=23
    · subst q; decide +kernel
    by_cases c : q=47
    · subst q; decide +kernel
    simpa [a,b,c] using regular_leaf hp h2 h5 h17 h3 hs a b c
  have factor (p : ℕ) (hp : p ∈ ({11,23,47} : Finset ℕ)) :
      (∏ q ∈ S, if q=p then correction p else 1) ≤ correction p := by
    rw [prod_ite_eq']
    split <;> first | exact le_rfl | exact hfix p hp
  have ha := factor 11 (by decide)
  have hb := factor 23 (by decide)
  have hc := factor 47 (by decide)
  have hsum : (∏ q ∈ S, t^(v q)) ≤ t^8 := by rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ hunit budget
  have posB (q : ℕ) (h : q ∈ S) : 0 ≤ (((q:ℚ)+1)/(q-1:ℚ)) := by
    obtain ⟨hp,h2,h5,h17,h3,hs⟩ := roots q h
    have pos : (2:ℚ) ≤ q := by exact_mod_cast hp.two_le
    exact div_nonneg (by linarith) (by linarith)
  have bound := Finset.prod_le_prod posB hq
  simp only [prod_mul_distrib] at bound
  have pos (p : ℕ) (hp : p ∈ ({11,23,47} : Finset ℕ)) : 0 ≤ ∏ q ∈ S, if q=p then correction p else 1 := by
    apply prod_nonneg; intro x hx; split <;> first | exact (zero_le_one.trans (hfix p hp)) | norm_num
  have p11 := pos 11 (by decide)
  have p23 := pos 23 (by decide)
  have p47 := pos 47 (by decide)
  have pT : 0 ≤ ∏ q ∈ S, t^(v q) := prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans hunit) _
  calc _ ≤ _ := bound
       _ ≤ t^8*correction 11*correction 23*correction 47 := by gcongr
       _ = _ := by norm_num [t,correction]

end E1052DivisorForestFive

/- Graham's leaf products after stripping the forced factors of the exponent-eleven balance. -/

namespace E1052DivisorForestFive

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem three_budget {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 3)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) :
    ∑ q ∈ Q,(q+1).factorization 3 ≤ 8 := by
  have dn : (∏ p ∈ Q, (p+1)) ∣ 2^(a+1)*6561*∏ p ∈ Q,p := E ▸ dvd_mul_left _ _
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd : ∀ p ∈ Q, p+1 ≠ 0 := fun p _ => by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq
      (show Nat.Prime 3 by decide) (hQ q hq).1).mp h).symm)
  have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h))
  have hkernel : Nat.factorization 6561 3 = 8 := by decide +kernel
  rw [Nat.factorization_prod_apply hd,Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ Q, q.factorization 3 = 0 := sum_eq_zero hq0
  simpa [hz] using v

/-- The stripped factor 8192 guarantees that the two-adic exponent is at least twelve. -/
theorem twelve_after_strip {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) : 12 ≤ a := by
  have dn : 8192 ∣ 2^(a+1)*6561*∏ p ∈ Q,p := by
    rw [← E]
    exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have v := (Nat.factorization_le_iff_dvd (by decide : 8192 ≠ 0) (by positivity)).mpr dn 2
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hQ q hq).1).mp h).symm)
  have hz : ∑ q ∈ Q, q.factorization 2 = 0 := sum_eq_zero hq0
  have hu : Nat.factorization 8192 2 = 13 := by decide +kernel
  have hv : Nat.factorization 6561 2 = 0 := by decide +kernel
  rw [hu,Nat.factorization_mul (by positivity) hnp,Nat.factorization_mul (by positivity)
    (by decide),Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    hv,Nat.factorization_prod_apply hnq,hz] at v
  omega

/-- Every admissible balanced kernel after stripping the six forced primes must contain five. -/
theorem five_after_strip {a : ℕ} {Q : Finset ℕ} (ha : 10 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 17)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) : 5 ∈ Q := by
  classical
  by_contra h5
  let β (p : ℕ) : ℚ := if p = 3 ∨ p = 7 then 1 else ((p:ℚ)+1)/(p-1:ℚ)
  have eqB (p : ℕ) (hp : p ∈ Q) : β p = ((p:ℚ)+1)/(p-1:ℚ) := by
    simp [β,(hQ p hp).2.2.1,(hQ p hp).2.2.2.1]
  have hb (p : ℕ) (hp : p ∈ Q) : 1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/(p-1:ℚ) := by
    rw [eqB p hp]
    exact ⟨one_add_le_B (hQ p hp).1.two_le,le_rfl⟩
  have bk := prime_dvd_prime_pow (e:=8) (show Nat.Prime 3 by decide)
  change ∀ c, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) at bk
  obtain ⟨L,hL,leaf,main⟩ := master_gen (fun p hp => ⟨(hQ p hp).1,(hQ p hp).2.1⟩) bk (by decide) E β hb
    (fun _ _ c hc _ _ hbad => False.elim (hbad (eqB c hc)))
  let T := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have hm (q : ℕ) (hq : q ∈ M) : ∃ i, q+1=2^i := by
    obtain ⟨hql,hnd⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hcp hc2 hc
    exact hnd ((mem_singleton.mp (leaf q hql c hcp hc2 hc)) ▸ hc)
  have mB := mersenne_bound β M (fun q h => (hQ q (hL (mem_filter.mp h).1)).1) hm
    (fun q h => by
      have hq := hL (mem_filter.mp h).1
      have pos : (0:ℚ) ≤ 1 / (q:ℚ) := by positivity
      exact ⟨lt_of_lt_of_le (by linarith) (hb q hq).1, (hb q hq).2⟩)
    (by norm_num [β])
  have sub : T ⊆ Q := (filter_subset _ _).trans hL
  have tb := three_budget (fun q h => ⟨(hQ q h).1,(hQ q h).2.2.1⟩) E
  have sm : ∑ q ∈ T, (q+1).factorization 3 ≤ 8 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans tb
  have bound := three_leaf_bound T (fun q h => by
    have p := hQ q (sub h)
    exact ⟨p.1,p.2.1,fun he => h5 (he ▸ sub h),p.2.2.2.2,(mem_filter.mp h).2,
      fun t ht => or_iff_not_imp_left.mpr (fun ht2 => mem_singleton.mp
        (leaf q (mem_filter.mp h).1 t (Nat.prime_of_mem_primeFactors ht) ht2
          (Nat.dvd_of_mem_primeFactors ht)))⟩) sm
  have tB : ∏ q ∈ T, β q ≤ (12/10:ℚ)*(24/22)*(48/46)*(70/69)^5 := by
    rwa [prod_congr rfl (fun q hq => eqB q (sub hq))]
  have eq : (∏ q ∈ T, β q)*(∏ q ∈ M, β q) = ∏ q ∈ L, β q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← eq] at main
  have mpos : 0 ≤ ∏ q ∈ M, β q := prod_nonneg (fun q h => by
    have p := hb q (hL (mem_filter.mp h).1)
    exact (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans p.1)
  have tpos : 0 ≤ ∏ q ∈ T, β q := prod_nonneg (fun q h =>
    (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans (hb q (sub h)).1)
  have powlb : (2:ℚ)^10 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have upper := calc
    (1+1/(2:ℚ)^a)*(8192/6561)*((∏ q ∈ T, β q)*(∏ q ∈ M, β q)) ≤
        (1025/1024)*(8192/6561)*(((12/10)*(24/22)*(48/46)*(70/69)^5)*
          ((β 3*β 7*β 31*β 127)*(2048/2047))) := by gcongr
    _ < 2 := by norm_num [β]
  exact (not_lt_of_ge main) upper

end E1052DivisorForestFive

namespace E1052DivisorForest
open Finset
/-- Five is forced in every stripped support by the existing Graham estimate. -/
theorem five_of_stripped {a : ℕ} {Q : Finset ℕ}
    (pp : ∀ p ∈ Q, Nat.Prime p ∧ 3 < p) (dis : Disjoint Q {7,17,67,83,331,661})
    (bal : (2^a+1)*8192*(∏ q ∈ Q,(q+1))=2^(a+1)*6561*(∏ q ∈ Q,q)) : 5 ∈ Q := by
  have twelve := E1052DivisorForestFive.twelve_after_strip
    (fun q (hq : q ∈ Q) => ⟨(pp q hq).1,by have := (pp q hq).2; omega⟩) bal
  exact E1052DivisorForestFive.five_after_strip (by omega) (fun q hq => by
    obtain ⟨pq,gt⟩ := pp q hq
    have hx : q ∉ ({7,17,67,83,331,661} : Finset ℕ) := fun h => Finset.disjoint_left.mp dis hq h
    refine ⟨pq,by omega,by omega,?_,?_⟩
    · rintro rfl; exact hx (by decide)
    · rintro rfl; exact hx (by decide)) bal


end E1052DivisorForest

/- A finite prime-window checker for one of the two components.
The path bound and enumeration adapt @aroth01's #42246. -/
namespace OddPrimeResidualSearch
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))


def divisorOffset (i : ℕ) : ℕ :=
  let page := i/64
  let digits : ℕ := (if Nat.blt page 12 then (if Nat.blt page 6 then (if Nat.blt page 3 then (if Nat.blt page 1 then 223094564271237991662003806625986147721936896 else (if Nat.blt page 2 then 374145846404403853060589194668641243374949618417664 else 93536818413024139744976358436826838005547874123776)) else (if Nat.blt page 4 then 5575186299632655785383929568162090376495168 else (if Nat.blt page 5 then 906694364710971998470656 else 633825300114114700748351602688))) else (if Nat.blt page 9 then (if Nat.blt page 7 then 730750819346016192943719343284890724691502792704 else (if Nat.blt page 8 then 134217728 else 98079714615416886934960171221931804702855790376781873152)) else (if Nat.blt page 10 then 0 else (if Nat.blt page 11 then 5575186299957174339080135226821397698314240 else 5857602936832164508831477567858524454847961366528)))) else (if Nat.blt page 18 then (if Nat.blt page 15 then (if Nat.blt page 13 then 34253988181086003025522186578737634539516985344 else (if Nat.blt page 14 then 633825300114114700748351602688 else 730750818686719107034401070324602422792451784704)) else (if Nat.blt page 16 then 23384026197294446691338186997132069444164979261440 else (if Nat.blt page 17 then 104209696778880453257403379881071062617402546022791512066 else 3923188584616675477482438981235026428161288722703766781952))) else (if Nat.blt page 21 then (if Nat.blt page 19 then 10141204801863451527866606419969 else (if Nat.blt page 20 then 748288838314102858854128511280615134611969503395840 else 8769009823985417509222108996297698118004314734592)) else (if Nat.blt page 23 then (if Nat.blt page 22 then 196159429230922976850662542028464780304731599069402628096 else 15211807202812539794255276670976) else (if Nat.blt page 24 then 85070591730234615865843651857942052864 else 0)))))
  (digits >>> (3*(i%64)))%8
def divisorAt (i : ℕ) : ℕ :=
  let page := i/64
  let digits : ℕ := (if Nat.blt page 3 then (if Nat.blt page 1 then 89833231486362570968823140660289355342220362047192479538814427936371629348460368030278635473632627560878191480119626534005115154244008773637851108495840151431110127683797126371176814114469883948678375799176330217212226397502213562778929335154141135839191668316298177382990515496766826678075532620604611036798648320 else (if Nat.blt page 2 then 39893998725557188222479751061558543160571615147615866518145204410212747030701417236212047654292852810446809593472580241837370319808143742458096184644952090025180632021188151513873392813505546040474177662204528637289367600635663430377619296700669881880948182104400793431630012702931401954098759598080 else 18966216011778354195848674379931948473836563896481444357225513885358340095926868207368926103403169747135828356277490495324674367771485284261889495974637217520866148639866334125192412891295515919105295030426826843179514224248772182665940645359515809203196044281648815740104577254940889158240083509248)) else (if Nat.blt page 5 then (if Nat.blt page 4 then 12425942099938422228862228793128105212549427183528574662856583507251009271114484467572930712624006877368556757523816681123934789056005102870229289120720573903846631367367094015774649527805511184872662750177149339734122476019368350053986590081714058469253526342127069473070844691933700710731121819695 else 348303062203302073859011147824630858691472946538900433444667652261974427702784696767072231234867554868260657372089054908147091693152013883529284316369532780097898850478843637624960178978026189991268284548006759819051414275958638010994734308159487014864710392281382158166612838413766028426767759609616671834112) else (if Nat.blt page 6 then 5598033313321895584191710124936707340574254627183972924737543244096505131476726847209639029304657402837507918839763675964174093318620830111971908306712876985440820042134522689342224377398926087081434589264475896206807116821767303831353260954353053099534393734499027840222183694374581778897386836990021668018986105700352 else 509742053165758544451659705973255294881787730272362706317978342070525189123434180282961355830542189366475025585887203399546653890895616451118198133942881195413875950960814820939530240)))
  (digits >>> (17*(i%64)))%131072
def hint (p : ℕ) := if p%3 == 0 then 3 else if p%5 == 0 then 5 else if p%7 == 0 then 7 else if p%11 == 0 then 11 else if p%13 == 0 then 13 else divisorAt ((p+divisorOffset (p%1543))%427)
def comp (p : ℕ) : Bool :=
  let d := hint p
  Nat.blt 1 d && Nat.blt d p && (p % d == 0)
/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 2 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 2 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 6).filter (fun j => (3 ^ j * S) % 3 ^ 4 != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) (_ : ℕ) (l : List ℕ) : Option (ℕ × List ℕ) :=
  let live := l.filter (fun p => !dead X Y p)
  (minOpt live).map (fun v => (v,live.filter (fun p => p != v)))

structure Spec where
  charge : ℕ
  scale : ℕ
  base : Bool
  deriving DecidableEq

def weight (P : Finset ℕ) : ℚ := ∏p∈P,(1+1/(p:ℚ))
def padding (m : Spec) := 3^(5-m.charge)
def upOkA (m : Spec) (Pi S : ℕ) := Nat.blt (6561*340282366920938463463374607431768211457*Pi) (340282366920938463463374607431768211456*m.scale*S)
def upOk (m : Spec) (X : List ℕ) := upOkA m X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 6 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 6 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 6 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 6 == 0 then 3 else if (3 ^ 5 * S) % 3 ^ 6 == 0 then 4 else 5

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/

def ledgerLeft (m : Spec) (X : List ℕ) := ledgerLeftA (padding m * succProd X)
def lowOkA (m : Spec) (O : List ℕ) (S Pi N : ℕ) :=
  Nat.ble 5 N && Nat.blt
    (340282366920938463463374607431768211457*m.scale*S*(N+1)^(O.length+ledgerLeftA (padding m*S)+1))
    (6561*340282366920938463463374607431768211456*Pi*(N-1)^(O.length+ledgerLeftA (padding m*S))*(N-3))
def lowOk (m : Spec) (X : List ℕ) (N : ℕ) := lowOkA m (opens X) (succProd X) X.prod N
structure Ctx (P : Finset ℕ) (m : Spec) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1

  led : ¬ 3^4 ∣ ∏ p∈P,(p+1)
  cap : ¬ 3^6 ∣ padding m * ∏ p∈P,(p+1)
  root : m.base=true → ∃r∈P,1048576≤r ∧ 3∣r+1
  lower : (6561:ℚ)*340282366920938463463374607431768211456 ≤ 340282366920938463463374607431768211457*(m.scale:ℚ)*weight P
  upper : 340282366920938463463374607431768211456*(m.scale:ℚ)*weight P ≤ (6561:ℚ)*340282366920938463463374607431768211457
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)


theorem not_comp {p : ℕ} (hp : p.Prime) (_hp2 : p≠2) : comp p=false  := by
  by_contra h
  unfold comp at h
  rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, beq_iff_eq] at h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with e | e <;> omega
theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ)
    (h : firstLive X Y f l = some (y,r)) :
    y∈l ∧ dead X Y y=false ∧ (∀v∈l, dead X Y v=false → y≤v) ∧
      (∀v∈l,dead X Y v=false → v≠y → v∈r) ∧ ∀ v∈r,v∈l := by
  let live := l.filter (fun p => !dead X Y p)
  change (minOpt live).map _ = some (y,r) at h
  cases hn : minOpt live with
  | none => simp [hn] at h
  | some v =>
    rw [hn] at h
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨mem,least⟩:=minOpt_some live v hn
    have iff (p : ℕ) : p∈live ↔ p∈l ∧ dead X Y p=false := by simp [live]
    refine ⟨((iff _).mp mem).1,((iff _).mp mem).2,fun p hp hd => least p ((iff _).mpr ⟨hp,hd⟩),?_,?_⟩
    · intro p hp hd diff
      exact List.mem_filter.mpr ⟨(iff _).mpr ⟨hp,hd⟩,by simpa using diff⟩
    · intro p hp; exact ((iff _).mp (List.mem_filter.mp hp).1).1

theorem firstLive_none (X Y : List ℕ) (f : ℕ) (l : List ℕ) (_ : l.length < f)
    (h : firstLive X Y f l=none) : ∀v∈l,dead X Y v=true := by
  have hn : minOpt (l.filter (fun p => !dead X Y p))=none := by simpa [firstLive] using h
  have empty:=minOpt_none _ hn
  intro v hv
  by_contra! hd
  have mem : v∈l.filter (fun p => !dead X Y p) := by simp [hv,hd]
  rw [empty] at mem
  exact List.not_mem_nil mem

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 2)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 2 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 2 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 6 ∣ 3 ^ a * s) : 3 ^ 6 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.


def reserveOk (m : Spec) (X : List ℕ) (S : ℕ) : Bool :=
  ((padding m*S)%729 == 0) ||
    (m.base && (padding m*S)%243 == 0 && !(X.any (fun x => Nat.ble 1048576 x)))

theorem reserve_kill {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hc : reserveOk m X (succProd X) = true) : False := by
  simp only [reserveOk,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
  rcases hc with full | ⟨⟨base,used⟩,outside⟩
  · have d := prod_mul_dvd h.1 h.2.1 (T:=∅) (Finset.empty_subset _) (by simp)
    simp only [Finset.prod_empty,one_mul] at d
    exact C.cap ((Nat.dvd_of_mod_eq_zero full).trans (Nat.mul_dvd_mul_left _ d))
  · obtain ⟨r,hr,big,d3⟩ := C.root base
    have nr : r ∉ X := by
      intro hin
      have hit : X.any (fun x => Nat.ble 1048576 x) = true :=
        List.any_eq_true.mpr ⟨r,hin,Nat.ble_eq.mpr big⟩
      simp [hit] at outside
    have d := prod_mul_dvd h.1 h.2.1 (T:={r}) (Finset.singleton_subset_iff.mpr hr)
      (fun x hx => (Finset.mem_singleton.mp hx) ▸ nr)
    rw [Finset.prod_singleton] at d
    have d' := Nat.mul_dvd_mul d3 (Nat.dvd_of_mod_eq_zero used)
    rw [mul_left_comm (r+1)] at d'
    exact C.cap (d'.trans (Nat.mul_dvd_mul_left _ d))
theorem cand_mem {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX hc2 fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 6 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 4 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ 4 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp


theorem partial_weight {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) : (succProd X:ℚ)/X.prod ≤ weight P := by
  have pos : ∀x∈X,0<x := fun x hx => (C.hP x (h.1 x hx)).1.pos
  have sub : X.toFinset ⊆ P := fun x hx => h.1 x (List.mem_toFinset.mp hx)
  unfold weight
  rw [←weight_list X pos,←List.prod_toFinset _ h.2.1]
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p hp; positivity
  · intro p hp _; have : (0:ℚ) ≤ 1 / (p:ℚ) := by positivity
    linarith

theorem up_kill {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (chk : upOk m X = true) : False := by
  have pos : (0:ℚ)<X.prod := by exact_mod_cast List.prod_pos (fun x hx => (C.hP x (h.1 x hx)).1.pos)
  have lim := (mul_le_mul_of_nonneg_left (partial_weight C h)
      (by positivity : 0≤340282366920938463463374607431768211456*(m.scale:ℚ))).trans C.upper
  rw [←mul_div_assoc,div_le_iff₀ pos] at lim
  have v := Nat.blt_eq.mp chk
  exact (not_lt_of_ge lim) (by exact_mod_cast v)
theorem final_ineq {S Pi N E F G : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : F * S * (N + 1) ^ (E + 1) < G * Pi * (N - 1) ^ E * (N - 3)) :
    (F : ℚ) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < G := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (F : ℚ) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      ((F : ℚ) * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        ((Pi : ℚ) * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk m X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change 340282366920938463463374607431768211457 * m.scale * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft m X + 1) <
    6561 * 340282366920938463463374607431768211456 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft m X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX hc2
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 6 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * (padding m * succProd X) :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      rw [mul_left_comm] at hd
      exact C.cap (hd.trans (Nat.mul_dvd_mul_left _ ((Nat.mul_dvd_mul_right h2 _).trans h1)))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft m X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega : 6 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft m X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft m X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP

  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have lim := final_ineq hN5 hPipos hnum
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at lim
  have hQle := hpath.trans hRbound
  have hs := C.lower
  unfold weight at hs
  rw [←hsplitP] at hs
  have cmp := mul_le_mul_of_nonneg_left hQle
    (by positivity : 0 ≤ (340282366920938463463374607431768211457:ℚ)*m.scale*((succProd X:ℚ)/X.prod))
  linarith only [hs,cmp,lim]
def search (m : Spec) (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA m Pi S || lowOkA m O S Pi N || reserveOk m X S || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      match firstLive X Y (l.length + 1) l with
      | none => search m holes f X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1))
      | some (y, r) =>
        lowOkA m O S Pi y || (search m holes f (y :: X) Y y (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA (opensCons y X O) ((y + 1) * S) y) &&
          search m holes f X (y :: Y) N O S Pi r)

theorem sound {m : Spec} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      search m holes f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · exact reserve_kill C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hnone
        have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
        refine sound C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun v hv _ => hv)
          (fun v hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold cands candsA at hyc
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        unfold dead at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        rw [Bool.or_eq_true] at h
        rcases h with lo|h
        · exact low_kill C hs' lo
        rw [Bool.and_eq_true] at h
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
        by_cases hy : y ∈ P
        · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) y = cands (y :: X) y := by
            unfold cands
            rw [opens_cons]
            rfl
          exact sound C holes hh f (y :: X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C holes hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

/-- One evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound {m : Spec} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search m holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun v hv _ => hv) (fun v hv => hv) h


end OddPrimeResidualSearch

namespace OddPrimeResidualParts
open OddPrimeResidualSearch
def x0 : List ℕ := [262111,94207,15583,8191,5503,487,127,61,43,37,31,23,19,5,11]
def y0 : List ℕ := [407221,131071,37591,16381,9397,3181,1471,367,73,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0 {P : Finset ℕ} (C : Ctx P ⟨3,4096,false⟩) : St P x0 y0 524221 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x1 : List ℕ := [1397761,524287,524221,262111,131071,15583,8191,5503,487,127,61,43,37,31,23,19,5,11]
def y1 : List ℕ := [1048573,407221,94207,37591,16381,9397,3181,1471,367,73,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1 {P : Finset ℕ} (C : Ctx P ⟨3,4096,false⟩) : St P x1 y1 1397761 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x2 : List ℕ := [262111,131071,15583,8191,5503,487,127,61,43,37,31,23,19,5,11]
def y2 : List ℕ := [94207,37591,16381,9397,3181,1471,367,73,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2 {P : Finset ℕ} (C : Ctx P ⟨3,4096,false⟩) : St P x2 y2 262111 → False := by
  apply chunk_sound C [(x1,y1,1397761)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d1 C

def x3 : List ℕ := [15583,8191,5503,487,127,61,43,37,31,23,19,5,11]
def y3 : List ℕ := [37591,16381,9397,3181,1471,367,73,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3 {P : Finset ℕ} (C : Ctx P ⟨3,4096,false⟩) : St P x3 y3 62329 → False := by
  apply chunk_sound C [(x0,y0,524221),(x2,y2,262111)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d0 C
  · exact d2 C

def x4 : List ℕ := [9397,8191,487,127,61,43,37,31,23,19,5,11]
def y4 : List ℕ := [5503,3181,1471,367,73,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4 {P : Finset ℕ} (C : Ctx P ⟨3,4096,false⟩) : St P x4 y4 9397 → False := by
  apply chunk_sound C [] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  simp

def x5 : List ℕ := [487,127,61,43,37,31,23,19,5,11]
def y5 : List ℕ := [3181,1471,367,73,3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5 {P : Finset ℕ} (C : Ctx P ⟨3,4096,false⟩) : St P x5 y5 3889 → False := by
  apply chunk_sound C [(x3,y3,62329),(x4,y4,9397)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact d3 C
  · exact d4 C

def x6 : List ℕ := [43,37,31,23,19,5,11]
def y6 : List ℕ := [3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6 {P : Finset ℕ} (C : Ctx P ⟨3,4096,false⟩) : St P x6 y6 43 → False := by
  apply chunk_sound C [(x5,y5,3889)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d5 C

def x7 : List ℕ := [5,11]
def y7 : List ℕ := [3,7,17,67,83,331,661]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7 {P : Finset ℕ} (C : Ctx P ⟨3,4096,false⟩) : St P x7 y7 5 → False := by
  apply chunk_sound C [(x6,y6,43)] ?_ 1024 _ _ _ (by decide) (by decide +kernel)
  intro X Y N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact d6 C
end OddPrimeResidualParts
namespace OddPrimeResidualNoSmall
open OddPrimeResidualSearch
theorem cleared {P : Finset ℕ} (C : Ctx P ⟨3,4096,false⟩)
    (h : St P [5,11] [3,7,17,67,83,331,661] 5) : False := OddPrimeResidualParts.d7 C h
end OddPrimeResidualNoSmall

/- Remove a large seed prime whose successor is divisible by 81 in the odd-exponent branch. -/
namespace OddPrimeResidualContext
open Finset OddPrimeResidualSearch
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow three_dvd_two_pow_add_one)

private theorem squeeze {D Z W : ℚ} (hD : 4*(2:ℚ)^128≤D) (hZ : 4*(2:ℚ)^128≤Z)
    (hW : 0≤W) (eqn : (D+1)*(Z+1)*(4096*W)=6561*D*Z) :
    6561*(2:ℚ)^128≤((2:ℚ)^128+1)*4096*W ∧ 4096*W≤6561 := by
  let K : ℚ := 2^128
  change 4*K≤D at hD
  change 4*K≤Z at hZ
  change 6561*K≤(K+1)*4096*W ∧ _
  have k : 1≤K := by norm_num [K]
  have d : 0<D := by linarith
  have z : 0<Z := by linarith
  have small : (D+1)*(Z+1)*K≤D*Z*(K+1) := by
    nlinarith only [mul_le_mul_of_nonneg_right hD z.le,mul_le_mul_of_nonneg_left hZ d.le,
      mul_le_mul_of_nonneg_left (show 1≤D by linarith) (show 0≤K by linarith)]
  have wide : D*Z≤(D+1)*(Z+1) := by nlinarith
  have non : 0≤4096*W := by positivity
  constructor
  · apply (mul_le_mul_iff_of_pos_right (mul_pos d z)).mp
    linear_combination (norm := ring_nf) (K * eqn.symm) + (mul_le_mul_of_nonneg_right small non)
    exact le_rfl
  · apply (mul_le_mul_iff_of_pos_right (mul_pos d z)).mp
    linear_combination (norm := ring_nf) eqn + (mul_le_mul_of_nonneg_right wide non)
    exact le_rfl

theorem strip {a z : ℕ} {Q : Finset ℕ} (odd : Odd a) (ha : 130≤a) (hz : z∈Q)
    (zlower : 2^130≤z) (zdiv : z∣2^a+1) (zpay : 3^4∣z+1)
    (qp : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*8192*(∏ p∈Q,(p+1))=2^(a+1)*6561*(∏ p∈Q,p)) :
    Ctx (Q.erase z) ⟨3,4096,false⟩ := by
  classical
  have pair := fun p (h:p∈Q) => And.intro (qp p h).1 (qp p h).2.1
  have dlower : (2:ℕ)^130≤2^a := Nat.pow_le_pow_right (by decide) ha
  obtain ⟨close,_,unique,sep,_,sq,_,_⟩ := facts pair (prime_dvd_prime_pow (e:=8) Nat.prime_three) E
  have off {p : ℕ} (h:p≠3) : p∉({3}:Finset ℕ) := by simpa using h
  let P := Q.erase z
  have sub : P⊆Q := Finset.erase_subset _ _
  have budget : ¬3^8∣∏p∈Q,(p+1) := by
    intro hb
    have three := three_dvd_two_pow_add_one (Nat.odd_iff.mp odd)
    have dl : 3∣(2^a+1)*8192 := dvd_mul_of_dvd_left three _
    have big := Nat.mul_dvd_mul dl hb
    rw [E] at big
    have b : 3^8*3 ∣ 3^8*(2^(a+1)*(∏p∈Q,p)) := by
      convert big using 1 <;> ring
    have d := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3^8) b
    rcases Nat.prime_three.dvd_mul.mp d with two|sup
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow two)
    obtain ⟨q,hq,div⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp sup
    exact (qp q hq).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (qp q hq).1).mp div).symm
  have shift := Finset.mul_prod_erase Q (fun p : ℕ => p+1) hz
  have strict : ¬3^4∣∏p∈P,(p+1) := by
    intro h
    apply budget
    rw [←shift]
    exact (Nat.mul_dvd_mul zpay h : 3^4*3^4 ∣ (z+1)*(∏p∈P,(p+1)))
  have prodQ : (0:ℚ)<∏p∈Q,(p:ℚ) := Finset.prod_pos (fun p h => by exact_mod_cast (qp p h).1.pos)
  let D : ℚ := 2^a
  have total : (D+1)*4096*weight Q=6561*D := by
    have lifted := congrArg (fun x : ℕ => (x:ℚ)) E
    have eqn : ((2:ℚ)^a+1)*8192*(∏p∈Q,((p:ℚ)+1))=(2:ℚ)^(a+1)*6561*(∏p∈Q,(p:ℚ)) := by
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_prod,Nat.cast_ofNat] using lifted
    rw [pow_succ] at eqn
    have fractions : weight Q=(∏p∈Q,((p:ℚ)+1))/(∏p∈Q,(p:ℚ)) := by
      rw [←Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p h
      have pn : (p:ℚ)≠0 := by exact_mod_cast (qp p h).1.ne_zero
      rw [add_div,div_self pn]
    rw [fractions,←mul_div_assoc,div_eq_iff prodQ.ne']
    dsimp [D]; linarith only [eqn]
  have split := Finset.mul_prod_erase Q (fun p : ℕ => 1+1/(p:ℚ)) hz
  change (1+1/(z:ℚ))*weight P=weight Q at split
  have zp : (0:ℚ)<z := by exact_mod_cast (qp z hz).1.pos
  have zeq : ((z:ℚ)+1)*weight P=(z:ℚ)*weight Q := by
    rw [←split]; field_simp
  have mass : (D+1)*((z:ℚ)+1)*(4096*weight P)=6561*D*z := by
    linear_combination (D+1)*4096*zeq + z*total
  have scalar : (4:ℚ)*2^128=2^130 := by rw [show 130=128+2 by decide,pow_add]; ring
  have lp : (4:ℚ)*2^128≤D := by rw [scalar]; dsimp [D]; exact_mod_cast dlower
  have lz : (4:ℚ)*2^128≤z := by rw [scalar]; exact_mod_cast zlower
  have positive : 0≤weight P := Finset.prod_nonneg (fun p _ => by positivity)
  have bounds := squeeze lp lz positive mass
  refine ⟨fun p h => pair p (sub h),?_,?_,?_,strict,?_,?_,?_,?_⟩
  · intro c pr c2 c3 p h dv
    exact Finset.mem_erase.mpr ⟨fun eq => sep z (qp z hz).1 (qp z hz).2.1 (off (qp z hz).2.2) zdiv p (sub h) (eq ▸ dv),close c pr c2 (off c3) p (sub h) dv⟩
  · intro c pr c2 c3 p h r hr; exact unique c pr c2 (off c3) p (sub h) r (sub hr)
  · intro c pr c2 c3 p h; exact sq c pr c2 (off c3) p (sub h)
  · intro h; apply strict; exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3^2) h
  · simp
  · convert bounds.1 using 1 <;> norm_num [P]
  · change _ * (4096:ℚ) * weight P ≤ _
    norm_num at bounds ⊢
    linarith only [bounds.2]

end OddPrimeResidualContext

/- A seed root cannot pay four factors of three when the exponent is very large. -/
namespace OddPrimeResidualBound
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3 (primes_in_support)
theorem bound {p z : ℕ} (pp : p.Prime) (po : Odd p) (big : 2^130≤p)
    (dis : Disjoint (((fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] ((2^p+1).primeFactors.filter (3<·)))) {7,17,67,83,331,661}) (eleven : 11∈((fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] ((2^p+1).primeFactors.filter (3<·))))
    (E : (2^p+1)*8192*(∏q∈((fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] ((2^p+1).primeFactors.filter (3<·))),(q+1))=2^(p+1)*6561*(∏q∈((fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] ((2^p+1).primeFactors.filter (3<·))),q))
    (hz : z∈((fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] ((2^p+1).primeFactors.filter (3<·)))) (zd : z∣2^p+1) : ¬81∣z+1 := by
  intro pay
  have qp:=primes_in_support p
  have info (q : ℕ) (h : q∈((fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] ((2^p+1).primeFactors.filter (3<·)))) : q.Prime ∧ q≠2 ∧ q≠3 := by
    have hh := qp q h
    exact ⟨hh.1,by omega,by omega⟩
  have five:=E1052DivisorForest.five_of_stripped qp dis E
  have grow:=(OddPrimeRoots.progression pp po (qp z hz).1 (qp z hz).2 zd).2
  have ctx:=OddPrimeResidualContext.strip po (by omega) hz (by omega) zd pay info E
  apply OddPrimeResidualNoSmall.cleared ctx
  refine ⟨?_,by decide,?_,?_⟩
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> apply Finset.mem_erase.mpr <;> constructor <;> first | omega | assumption
  · intro q h member
    have original:=Finset.mem_of_mem_erase member
    have gt:=(qp q original).2
    have avoid:=Finset.disjoint_left.mp dis original
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | exact avoid (by decide)
  · intro q h small
    have inf:=qp q (Finset.mem_of_mem_erase h)
    interval_cases q <;> norm_num at inf
end OddPrimeResidualBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3_H3_R1.H1 := by
  intro p pp big roots Q dis eleven E z hz zd
  exact OddPrimeResidualBound.bound pp (pp.odd_of_ne_two (by omega)) big dis eleven E hz zd
