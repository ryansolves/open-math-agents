import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! Equal unitary-divisor ratios permit replacement of coprime factors. -/
namespace CoreExchange

def sigma (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (1+p^n.factorization p)

theorem perfect_iff {n : ℕ} (hn : n ≠ 0) :
    Erdos1052.IsUnitaryPerfect n ↔ sigma n = 2*n := by
  unfold sigma
  rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn,
      OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_sum_proper_add hn]
  change (_ = n ∧ 0 < n) ↔ _ + n = 2*n
  omega

theorem sigma_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hc : x.Coprime y) :
    sigma (x*y) = sigma x * sigma y := by
  unfold sigma
  have dis := Finset.disjoint_left.mp hc.disjoint_primeFactors
  have zero {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hm : p ∉ n.primeFactors) :
      n.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun d => hm (Nat.mem_primeFactors.mpr ⟨hp,d,hn⟩))
  rw [hc.primeFactors_mul, Finset.prod_union hc.disjoint_primeFactors, Nat.factorization_mul hx hy]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    simp [zero hy (Nat.prime_of_mem_primeFactors hp) (dis hp)]
  · apply Finset.prod_congr rfl
    intro p hp
    simp [zero hx (Nat.prime_of_mem_primeFactors hp) (fun h => dis h hp)]

theorem sigma_prime_pow {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    sigma (p^e) = 1+p^e := by
  simp [sigma, Nat.primeFactors_pow _ he, hp.primeFactors, hp.factorization_self]

theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma p = 1+p := by
  simpa using sigma_prime_pow (e:=1) hp one_ne_zero

def five : ℕ := 3^5 * 61 * 31
def seven : ℕ := 3^7 * 547 * 137 * 23

theorem same_ratio : sigma five * seven = sigma seven * five := by
  unfold five seven
  rw [sigma_mul (x:=3^5*61) (y:=31) (by decide) (by decide) (by decide),
      sigma_mul (x:=3^5) (y:=61) (by decide) (by decide) (by decide),
      sigma_mul (x:=3^7*547*137) (y:=23) (by decide) (by decide) (by decide),
      sigma_mul (x:=3^7*547) (y:=137) (by decide) (by decide) (by decide),
      sigma_mul (x:=3^7) (y:=547) (by decide) (by decide) (by decide),
      sigma_prime_pow (p:=3) (e:=5) (by decide) (by decide),
      sigma_prime_pow (p:=3) (e:=7) (by decide) (by decide),
      sigma_prime (p:=61) (by norm_num), sigma_prime (p:=31) (by norm_num),
      sigma_prime (p:=547) (by norm_num), sigma_prime (p:=137) (by norm_num),
      sigma_prime (p:=23) (by norm_num)]
  norm_num

theorem perfect_exchange {k : ℕ} (hk : k ≠ 0) (h5 : five.Coprime k) (h7 : seven.Coprime k) :
    Erdos1052.IsUnitaryPerfect (five*k) ↔ Erdos1052.IsUnitaryPerfect (seven*k) := by
  rw [perfect_iff (Nat.mul_ne_zero (by decide) hk), perfect_iff (Nat.mul_ne_zero (by decide) hk),
      sigma_mul (by decide) hk h5, sigma_mul (by decide) hk h7]
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_left (show 0 < five by decide)
    calc
      five * (sigma seven * sigma k) = (sigma seven * five) * sigma k := by ring
      _ = (sigma five * seven) * sigma k := by rw [same_ratio]
      _ = seven * (sigma five * sigma k) := by ring
      _ = five * (2 * (seven * k)) := by rw [h]; ring
  · intro h
    apply Nat.eq_of_mul_eq_mul_left (show 0 < seven by decide)
    calc
      seven * (sigma five * sigma k) = (sigma five * seven) * sigma k := by ring
      _ = (sigma seven * five) * sigma k := by rw [same_ratio]
      _ = five * (sigma seven * sigma k) := by ring
      _ = seven * (2 * (five * k)) := by rw [h]; ring

theorem binary_exponent {k : ℕ} (hk : k ≠ 0) :
    padicValNat 2 (five*k) = padicValNat 2 (seven*k) := by
  rw [← Nat.factorization_def _ Nat.prime_two, ← Nat.factorization_def _ Nat.prime_two,
      Nat.factorization_mul (by decide : five ≠ 0) hk, Nat.factorization_mul (by decide : seven ≠ 0) hk]
  simp [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ five),
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ seven)]

def oddCount (n : ℕ) : ℕ := (n.primeFactors.filter (· ≠ 2)).card

theorem oddCount_mul {x y : ℕ} (h : x.Coprime y) :
    oddCount (x*y) = oddCount x + oddCount y := by
  unfold oddCount
  rw [h.primeFactors_mul, Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.disjoint_primeFactors.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem count_five : oddCount five = 3 := by
  unfold oddCount five
  simp only [Nat.primeFactors_mul (by decide : 3^5*61 ≠ 0) (by decide : 31 ≠ 0),
    Nat.primeFactors_mul (by decide : 3^5 ≠ 0) (by decide : 61 ≠ 0),
    Nat.primeFactors_pow 3 (by decide : 5 ≠ 0), (by norm_num : Nat.Prime 3).primeFactors,
    (by norm_num : Nat.Prime 61).primeFactors, (by norm_num : Nat.Prime 31).primeFactors]
  decide

theorem count_seven : oddCount seven = 4 := by
  unfold oddCount seven
  simp only [Nat.primeFactors_mul (by decide : 3^7*547*137 ≠ 0) (by decide : 23 ≠ 0),
    Nat.primeFactors_mul (by decide : 3^7*547 ≠ 0) (by decide : 137 ≠ 0),
    Nat.primeFactors_mul (by decide : 3^7 ≠ 0) (by decide : 547 ≠ 0),
    Nat.primeFactors_pow 3 (by decide : 7 ≠ 0), (by norm_num : Nat.Prime 3).primeFactors,
    (by norm_num : Nat.Prime 547).primeFactors, (by norm_num : Nat.Prime 137).primeFactors,
    (by norm_num : Nat.Prime 23).primeFactors]
  decide

/-- The fifteen-prime classification implies a seventeen-prime threshold for
the seventh-power core with a remainder coprime to both cores. -/
theorem seventeen_of_fifteen
    (classified : ∀ n, Erdos1052.IsUnitaryPerfect n → 9 ∣ n → oddCount n ≤ 15 → n = 90)
    {k : ℕ} (hk : k ≠ 0) (h5 : five.Coprime k) (h7 : seven.Coprime k)
    (perfect : Erdos1052.IsUnitaryPerfect (seven*k)) : 17 ≤ oddCount (seven*k) := by
  have eq5 := oddCount_mul h5
  have eq7 := oddCount_mul h7
  rw [count_five] at eq5
  rw [count_seven] at eq7
  by_contra! small
  have h := classified (five*k) ((perfect_exchange hk h5 h7).mpr perfect)
    (dvd_mul_of_dvd_left (by decide : 9 ∣ five) _) (by omega)
  have big := Nat.le_mul_of_pos_right five (Nat.pos_of_ne_zero hk)
  have : 90 < five := by decide
  omega

#print axioms perfect_exchange
#print axioms binary_exponent
#print axioms seventeen_of_fifteen
end CoreExchange
