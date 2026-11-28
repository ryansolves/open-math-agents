import SevenPeerGeometry

/-! Reuse the geometric quotient theorem of @VestigeClub (#45124) at level 24. -/
namespace SevenResidualBound

private theorem level {b a : ℕ} {Q : Finset ℕ} (big : 51 ≤ b)
    (evenB : Even b) (baseDiv : 1048576 ∣ b) (blocked : ¬ (b+1).Prime)
    (ordinary : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 31) (no61 : 61 ∉ Q)
    (balance : (2^a+1)*256*(∏ p ∈ Q,(p+1)) = 2^(a+1)*243*(∏ p ∈ Q,p))
    (residue : a%(2*b)=b) : a ≤ b := by
  let j := a/(2*b)
  let u := 2*j+1
  have modrep := Nat.mod_add_div a (2*b)
  rw [residue] at modrep
  have form : a=b*u := calc
    a = b+(2*b)*j := modrep.symm
    _ = b*u := by dsimp [u]; ring
  have du : b∣a := ⟨u,form⟩
  have evenA : Even a := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp evenB).trans du)
  by_contra! large
  have hu : 2 ≤ u := by
    by_contra! low
    have h := Nat.mul_le_mul_left b (by omega : u≤1)
    rw [mul_one,←form] at h
    omega
  have prime := E5ExactLevels.forced_mersenne E1052NoThree.geometric_quotient_free
    ordinary no61 balance evenA evenB big (baseDiv.trans du) hu form (show Odd u from ⟨j,rfl⟩)
  exact blocked (Nat.prime_of_pow_sub_one_prime (by omega) prime).2

theorem bound : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  refine ⟨2^24,fun a Q hp h61 eq res => ?_⟩
  refine level (b:=2^24) (by decide) (by decide) (by decide) ?_ hp h61 eq ?_
  · exact Nat.not_prime_of_dvd_of_lt (show 257∣(2^24+1 : ℕ) by norm_num) (by decide) (by decide)
  · simpa only [show 2*(2:ℕ)^24=2^25 by decide] using res

#print axioms bound
end SevenResidualBound
