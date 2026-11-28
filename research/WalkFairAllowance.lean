import WalkFairHalasz

/-!
The second clause of Open Question 1 of Adams and Segal-Halevi, arXiv:2602.21687v3.
For every fixed allowance c >= 1 an explicit population size admits no c-balanced
assignment schedule. The argument builds on the finite Halász discrepancy theorem
and the counting identities of marcusbuffett in Left to Solve PR 14221.

To reproduce, use the project's Lean environment and the upstream commit
53427e6605ff50983dd6b506988b2a237e766665. Compile the unmodified
proofs/arxiv-2602.21687.lean under the module name WalkFairHalasz, then compile
this file with that module on LEAN_PATH.
-/
open Finset OMADisproofAux OMA.S_arxiv_2602_21687
namespace FairAllowance

/-- Test balance at the first rank still missing from the top B. -/
theorem deficit {n c : ℕ} (s : Fin n → Equiv.Perm (Fin n)) (hs : IsBalanced c s)
    (i : Fin n) (t B : ℕ) (ht : t ≤ n) (hB : B ≤ n) :
    (t:ℝ)*B/n - (countUpTo s i t B : ℝ) ≤ c := by
  let u := countUpTo s i t B
  have hn : (0:ℝ) < n := by exact_mod_cast Fin.pos i
  have cap : t*B ≤ (u+c)*n := by
    by_cases small : u < t
    · have order := hs i t (u+1) (by omega) (by omega) ht
      rw [show u+1+c-1=u+c by omega] at order
      have above : B < (u+c)*n/t+1 := by
        by_contra! h
        have contra := order.trans (countUpTo_mono s i t _ _ h)
        change u+1 ≤ u at contra
        omega
      exact (Nat.le_div_iff_mul_le (by omega : 0 < t)).mp (by omega : B ≤ (u+c)*n/t) |>
        fun h => (Nat.mul_comm t B) ▸ h
    · exact Nat.mul_le_mul (by omega) hB
  have realCap : (t:ℝ)*B ≤ ((u:ℝ)+c)*n := by exact_mod_cast cap
  have := (div_le_iff₀ hn).mpr realCap
  change (t:ℝ)*B/n - u ≤ c
  linarith

/-- Bounding the negative discrepancy for every player bounds the aggregate
absolute discrepancy because their signed discrepancies sum to zero. -/
theorem aggregate {n c : ℕ} (s : Fin n → Equiv.Perm (Fin n)) (hs : IsBalanced c s)
    (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hn : 0 < n) :
    ∑ i : Fin n, |(countUpTo s i a b : ℝ) - a*b/n| ≤ n*(2*(c:ℝ)) := by
  let D := fun i : Fin n => (countUpTo s i a b : ℝ) - a*b/n
  have totals : ∑ i, D i = 0 := by
    simp only [D,sum_sub_distrib,← Nat.cast_sum,sum_count s a b ha hb,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
    ring
  calc
    ∑ i, |D i| ≤ ∑ i, (D i + 2*c) := by
      apply sum_le_sum
      intro i _
      have := deficit s hs i a b ha hb
      dsimp [D]
      exact abs_le.mpr ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) c]⟩
    _ = _ := by simp [sum_add_distrib,totals]

theorem dyadic_bound {c N : ℕ} (s : Fin (2^(N+2)) → Equiv.Perm (Fin (2^(N+2))))
    (hs : IsBalanced c s) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (small : (N:ℝ)*t^2 ≤ 1) :
    t*N*(1-2*t) ≤ 384*c := by
  let n : ℕ := 2^(N+2)
  have hn : 0 < n := by dsimp [n]; positivity
  let D := fun (i : Fin n) (a b : ℕ) => |(countUpTo s i a b : ℝ) - a*b/n|
  have upper : ∑ i : Fin n, ∑ a ∈ range n, ∑ b ∈ range n, D i a b ≤
      ∑ i : Fin n, (n:ℝ)^2*(2*c) := by
    rw [sum_comm]
    calc
      _ = ∑ a ∈ range n, ∑ b ∈ range n, ∑ i, D i a b := sum_congr rfl (fun a _ => sum_comm)
      _ ≤ ∑ a ∈ range n, ∑ b ∈ range n, (n:ℝ)*(2*c) :=
        sum_le_sum fun a ha => sum_le_sum fun b hb =>
          aggregate s hs a b (mem_range.mp ha).le (mem_range.mp hb).le hn
      _ = _ := by simp only [sum_const,card_range,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  obtain ⟨i,_,good⟩ := exists_le_of_sum_le (univ_nonempty_iff.mpr ⟨⟨0,hn⟩⟩) upper
  have lower := halasz (N:=N) (px:=fun d : Fin n => d.val) (py:=fun d => ((s d).symm i).val)
    rfl ht ht' small
  have eq (a b : ℕ) : |Dsc (fun d : Fin n => d.val) (fun d => ((s d).symm i).val) a b|
      = D i a b := by rw [Dsc,abs_sub_comm]; change _ = |(countUpTo s i a b : ℝ)-_|
                      rw [countUpTo_eq_C]
  simp_rw [eq] at lower
  have pos : (0:ℝ) < (n:ℝ)^2 := by positivity
  apply (mul_le_mul_iff_right₀ pos).mp
  nlinarith only [lower,good]

theorem no_constant_balance (c : ℕ) :
    let M := 384*c+3
    let n := 2^(M^2+2)
    ¬ ∃ s : Fin n → Equiv.Perm (Fin n), IsBalanced c s := by
  let M := 384*c+3
  change ¬ ∃ s : Fin (2^(M^2+2)) → Equiv.Perm (Fin (2^(M^2+2))), IsBalanced c s
  intro ⟨s,hs⟩
  have hm : (0:ℝ) < M := by dsimp [M]; positivity
  have htwo : (2:ℝ) ≤ M := by dsimp [M]; push_cast; linarith
  have ht : (1:ℝ)/M ≤ 1/2 := (div_le_div_iff₀ hm (by norm_num)).mpr (by linarith)
  have hsmall : ((M^2 : ℕ) : ℝ) * (1/(M:ℝ))^2 ≤ 1 := by
    push_cast; apply le_of_eq; field_simp
  have h := dyadic_bound (N:=M^2) s hs (1/(M:ℝ)) (by positivity) ht hsmall
  have eq : (1/(M:ℝ))*((M^2 : ℕ) : ℝ)*(1-2*(1/(M:ℝ))) = M-2 := by
    push_cast; field_simp
  rw [eq] at h
  dsimp [M] at h
  push_cast at h
  linarith

/-- The second question in Section 7 has a negative answer. -/
theorem no_uniform_allowance :
    ¬ ∃ c : ℕ, 2 ≤ c ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ s : Fin n → Equiv.Perm (Fin n), IsBalanced c s := by
  rintro ⟨c,_,allSizes⟩
  exact no_constant_balance c (allSizes _ Nat.one_le_two_pow)

end FairAllowance
#print axioms FairAllowance.no_constant_balance
#print axioms FairAllowance.no_uniform_allowance
