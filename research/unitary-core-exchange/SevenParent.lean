import SevenResidualReduction

/-! Low primes in the residual balance must receive their factor from
another prime's shift. In particular, the source of 31 is very restricted. -/
namespace SevenParent

theorem lower_parent {a p : ℕ} {Q : Finset ℕ}
    (ordinary : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (balance : (2^a+1)*256*(∏ q ∈ Q,(q+1)) = 2^(a+1)*243*(∏ q ∈ Q,q))
    (level : a % 2^25 = 2^24) (hp : p ∈ Q) (low : p < 2^25+1) :
    ∃ q ∈ Q, p ∣ q+1 ∧ 2*p ≤ q+1 := by
  have pr := (ordinary p hp).1
  have p2 := (ordinary p hp).2.1
  have d : 2^24 ∣ a := by
    refine ⟨1+2*(a/2^25),?_⟩
    have e := Nat.mod_add_div a (2^25)
    rw [level] at e
    omega
  have source : ¬ p ∣ 2^a+1 := by
    rintro hd
    obtain ⟨j,hj⟩ := d
    have h : p ∣ (2^j)^(2^24)+1 := by
      rw [← pow_mul, Nat.mul_comm j]; rwa [← hj]
    obtain ⟨m,hm⟩ := Nat.pow_pow_add_primeFactors_one_lt pr p2 h
    norm_num at hm
    have two := pr.two_le
    omega
  have divisor : p ∣ 2^(a+1)*243*(∏ q ∈ Q,q) :=
    (Finset.dvd_prod_of_mem (fun q => q) hp).mul_left _
  rw [←balance] at divisor
  rcases pr.dvd_mul.mp divisor with d | d
  · rcases pr.dvd_mul.mp d with d | d
    · exact False.elim (source d)
    · have t : p ∣ 2^8 := d
      exact False.elim (p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t)))
  · obtain ⟨q,hq,hd⟩ := (pr.prime.dvd_finsetProd_iff _).mp d
    obtain ⟨j,hj⟩ := hd
    have oddp := pr.odd_of_ne_two p2
    have oddq := (ordinary q hq).1.odd_of_ne_two (ordinary q hq).2.1
    have j2 : 2 ≤ j := by
      by_contra! small
      obtain j0 | j1 : j = 0 ∨ j = 1 := by omega
      · simp [j0] at hj
      · simp [j1] at hj
        obtain ⟨u,hu⟩ := oddp
        obtain ⟨v,hv⟩ := oddq
        omega
    exact ⟨q,hq,⟨j,hj⟩,by rw [hj,mul_comm p j]; exact Nat.mul_le_mul_right p j2⟩

theorem parent_of_thirty_one {a : ℕ} {Q : Finset ℕ}
    (ordinary : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (balance : (2^a+1)*256*(∏ q ∈ Q,(q+1)) = 2^(a+1)*243*(∏ q ∈ Q,q))
    (level : a % 2^25 = 2^24) (hp : 31 ∈ Q) :
    61 ∈ Q ∨ ∃ q ∈ Q, 433 ≤ q ∧ 31 ∣ q+1 := by
  obtain ⟨q,hq,div,lb⟩ := lower_parent ordinary balance level hp (by decide)
  by_cases big : 433 ≤ q
  · exact Or.inr ⟨q,hq,big,div⟩
  have prime := (ordinary q hq).1
  obtain ⟨k,hk⟩ := div
  have : q=61 := by
    have hmin : 2 ≤ k := by omega
    have hmax : k ≤ 13 := by omega
    have elim (j : ℕ) (e : q = j) (composite : ¬ j.Prime) : q=61 := False.elim (composite (e ▸ prime))
    interval_cases k <;> norm_num at hk <;> first | omega | (apply elim (q+1-1) (by omega); rw [hk]; norm_num)
  exact Or.inl (this ▸ hq)

#print axioms parent_of_thirty_one
end SevenParent
