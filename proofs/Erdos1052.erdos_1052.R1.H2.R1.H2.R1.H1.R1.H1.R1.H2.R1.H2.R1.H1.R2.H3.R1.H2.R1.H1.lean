import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1
/-! The simple prime 5 already uses the single allowed factor of 3. Apply the resulting repeated-prime test to every eligible seed divisor. Credit: @ryansolves. -/
/- Every eligible binary-seed prime uses part of the same repeated-prime budget. -/
namespace TailBudgetObstruction
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1.Fermat

theorem square {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (n2 : 2∣n) (n5 : 5∣n)
    (s3 : ¬3^2∣n) (s5 : ¬5^2∣n) (pp : p.Prime) (res : p%3=2) (big : 5<p)
    (root : p∣2^(padicValNat 2 n)+1) : p^2∣n := by
  have div := component_divisor hn Nat.prime_two n2
    (((Nat.coprime_primes pp Nat.prime_two).mpr (by omega)) : p.Coprime 2)
    (by simpa [Nat.factorization_def n Nat.prime_two] using root)
  have blocked:=no_second_source (d:=1) (r:=5) (s:=3) hn pp div (by omega)
    (by decide) n5 s5 (by decide) (by decide) s3
    (by simpa only [pow_one] using (show 3∣p+1 by omega))
  have pos:=pp.factorization_pos_of_dvd hn.2.ne' div
  apply (pp.pow_dvd_iff_le_factorization hn.2.ne').mpr
  change n.factorization p%2≠1 at blocked
  omega

theorem budget {n : ℕ} {S T : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (n2 : 2∣n) (n5 : 5∣n) (spec : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (large : ∀p∈S,25000≤p)
    (cap : ∏p∈S,(1+5/(p:ℚ))≤5001/5000)
    (roots : ∀p∈T,p.Prime ∧ p%3=2 ∧ 5<p ∧ p∣2^(padicValNat 2 n)+1) :
    ∏p∈T,(1+5/(p:ℚ))≤5001/5000 := by
  have s3 : ¬3^2∣n := by intro h; have := large 3 ((spec 3).mpr ⟨by decide,by decide,h⟩);omega
  have s5 : ¬5^2∣n := by intro h; have := large 5 ((spec 5).mpr ⟨by decide,by decide,h⟩);omega
  apply (TailBudgetArithmetic.subtotal (S:=S) (T:=T) ?_).trans cap
  intro p hp
  obtain ⟨pp,res,big,root⟩:=roots p hp
  exact (spec p).mpr ⟨pp,by omega,square hn n2 n5 s3 s5 pp res big root⟩


end TailBudgetObstruction
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1.H1 := by
  intro n S hn n2 n5 spec large cap T roots
  exact TailBudgetObstruction.budget hn n2 n5 spec large cap roots
