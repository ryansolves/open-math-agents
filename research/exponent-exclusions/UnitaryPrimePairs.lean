import UnitaryExponentTransfer

/-! An unbounded family of squarefree semiprime restrictions on the exponent of two. -/

namespace UnitaryExponentTransfer

theorem companion_prime {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) :
    ∃ p : ℕ, p.Prime ∧ l < p ∧ p ∣ 2^l+1 := by
  have odd := hl.odd_of_ne_two (by omega)
  have h3 : 3 ∣ 2^l+1 := by
    simpa using (odd.nat_add_dvd_pow_add_pow (x:=2) (y:=1))
  let u := (2^l+1)/3
  have eqn : 3*u=2^l+1 := Nat.mul_div_cancel' h3
  have big : 32 ≤ 2^l := (show 2^5 ≤ 2^l from Nat.pow_le_pow_right (by decide) h5)
  obtain ⟨p,pp,pdu⟩ := Nat.exists_prime_and_dvd (show u≠1 by omega)
  have dp : p ∣ 2^l+1 := eqn ▸ (pdu.mul_left 3)
  have oddsum : Odd (2^l+1) := by
    have he : Even (2^l) := (by decide : Even 2).pow_of_ne_zero hl.ne_zero
    exact he.add_one
  have p2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k,hk⟩ := oddsum
    omega
  have p3 : p ≠ 3 := by
    rintro rfl
    have sq : 3^2 ∣ 2^l+1 := eqn ▸ (Nat.mul_dvd_mul_left 3 pdu)
    have hval := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (by decide) (by decide) (by decide) odd
    have ne : ¬3 ∣ l := fun h => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp h; omega
    simp [padicValNat.eq_zero_of_not_dvd ne] at hval
    have high := (padicValNat_dvd_iff_le (by positivity : 2^l+1≠0)).mp sq
    omega
  let : Fact p.Prime := ⟨pp⟩
  have poweq := (ZMod.natCast_eq_zero_iff _ _).mpr dp
  push_cast at poweq
  have hneg : (-2 : ZMod p)^l=1 := by
    rw [odd.neg_pow]
    linear_combination -poweq
  have nz : (-2 : ZMod p)≠0 := by
    intro hz
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using neg_eq_zero.mp hz)
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp this)
  have no1 : orderOf (-2 : ZMod p) ≠ 1 := by
    intro one
    have g := orderOf_eq_one_iff.mp one
    have z : (3 : ZMod p)=0 := by linear_combination -g
    exact p3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using z)))
  have eqord := ((Nat.dvd_prime hl).mp (orderOf_dvd_of_pow_eq_one hneg)).resolve_left no1
  have large := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [eqord] at large
  have hle := Nat.le_of_dvd (show 0 < p-1 by have := pp.two_le; omega) large
  exact ⟨p,pp,by omega,dp⟩

theorem forbidden_pair {n l p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hex : ∀ q, q.Prime ∧ q≠2 ∧ q^2 ∣ n ↔ q=3) (hp : p.Prime)
    (hp5 : 5 ≤ p) (div : p ∣ 2^l+1) (t : ℕ) :
    n.factorization 2 ≠ l*p*(2*t+1) := by
  intro heq
  have member := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have odd := (hp.odd_of_ne_two (by omega)).mul (show Odd (2*t+1) from ⟨t,rfl⟩)
  have more := odd.nat_add_dvd_pow_add_pow (x:=2^l) (y:=1)
  rw [one_pow, ← pow_mul, ← Nat.mul_assoc, ← heq] at more
  have pd : p ∣ n.factorization 2 := by rw [heq]; exact (dvd_mul_left p l).mul_right _
  have eq := single_three_exponent hn hex member hp (by omega) (Nat.dvd_gcd pd (div.trans more))
  omega

theorem prime_pair_family {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) :
    ∃ p : ℕ, p.Prime ∧ l<p ∧ ∀ n, Erdos1052.IsUnitaryPerfect n →
      (∀ q, q.Prime ∧ q≠2 ∧ q^2 ∣ n ↔ q=3) →
      ∀ t, n.factorization 2 ≠ l*p*(2*t+1) := by
  obtain ⟨p,pp,gt,div⟩ := companion_prime hl h5
  exact ⟨p,pp,gt,fun _ hn hex => forbidden_pair hn hex pp (by omega) div⟩

#print axioms prime_pair_family
end UnitaryExponentTransfer
