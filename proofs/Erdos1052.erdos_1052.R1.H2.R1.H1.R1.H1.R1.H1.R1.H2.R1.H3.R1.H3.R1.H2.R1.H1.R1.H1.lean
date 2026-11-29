import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1

/-! All nonpaying three-mod-five seed roots require distinct nonseed support primes in the nonquadratic residue classes. Credit: @ryansolves. -/

/- Successors of seed primes congruent to three modulo five require different new primes. -/
namespace SevenCompositeSuccessors
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

theorem divisor {F : ℕ} (residue : F%5=2) :
    ∃ r : ℕ, r.Prime ∧ r∣F ∧ (r%5=2 ∨ r%5=3) := by
  by_contra! bad
  have zero : ¬5∣F := by omega
  have all (r : ℕ) (mem : r∈F.primeFactorsList) : r%5=1 ∨ r%5=4 := by
    have rp:=Nat.prime_of_mem_primeFactorsList mem
    have rd:=Nat.dvd_of_mem_primeFactorsList mem
    have ex:=bad r rp rd
    have notzero : ¬5∣r := fun h => zero (h.trans rd)
    omega
  have closed (l : List ℕ) (h : ∀r∈l,r%5=1 ∨ r%5=4) : l.prod%5=1 ∨ l.prod%5=4 := by
    induction l with
    | nil => decide
    | cons a l ih =>
      obtain ha|ha := h a (List.mem_cons_self ..)
      all_goals
        obtain hl|hl := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
        all_goals rw [List.prod_cons,Nat.mul_mod,ha,hl] <;> decide
  have c:=closed _ all
  rw [Nat.prod_primeFactorsList (show F≠0 by omega)] at c
  omega

theorem successor {t r : ℕ} {Q : Finset ℕ} (ht : 2≤t)
    (qp : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3) (hr : r∈Q) (rd : r∣2^(2^t)+1)
    (r5 : r%5=3) (r3 : r%3≠2)
    (E : (2^(2^t)+1)*256*(∏q∈Q,(q+1))=2^(2^t+1)*243*(∏q∈Q,q)) :
    ∃ s∈Q, ¬s∣2^(2^t)+1 ∧ s∣r+1 ∧ (s%5=2 ∨ s%5=3) := by
  obtain ⟨k,hk⟩:=Nat.fermat_primeFactors_one_lt t r ht (qp r hr).1 rd
  have four : 4∣2^(t+2) := pow_dvd_pow 2 (by omega : 2≤t+2)
  have mul : 4∣k*2^(t+2) := dvd_mul_of_dvd_right four k
  let v := (r+1)/2
  have v5 : v%5=2 := by dsimp [v]; omega
  have odd : ¬2∣v := by dsimp [v]; omega
  have whole : r+1=2*v := by dsimp [v]; omega
  obtain ⟨s,sp,sd,res⟩:=divisor v5
  have divides : s∣r+1 := whole ▸ dvd_mul_of_dvd_right sd 2
  have n2 : s≠2 := fun e => odd (e ▸ sd)
  have n3 : s≠3 := by rintro rfl; omega
  have off : s∉({3}:Finset ℕ) := by simpa using n3
  obtain ⟨closed,_,_,disj,_⟩:=facts (fun q h => ⟨(qp q h).1,(qp q h).2.1⟩)
    (prime_dvd_prime_pow (e:=5) Nat.prime_three) E
  exact ⟨s,closed s sp n2 off r hr divides,fun root => disj s sp n2 off root r hr divides,divides,res⟩

end SevenCompositeSuccessors

/- The successor map gives a lower bound on the number of distinct nonseed support primes. -/
namespace SevenCompositeMatching
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

theorem bound {t : ℕ} {Q : Finset ℕ} (ht : 2≤t)
    (qp : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^(2^t)+1)*256*(∏q∈Q,(q+1))=2^(2^t+1)*243*(∏q∈Q,q)) :
    let F := 2^(2^t)+1
    (Q.filter (fun r => r∣F ∧ r%5=3 ∧ r%3≠2)).card ≤
      (Q.filter (fun s => ¬s∣F ∧ (s%5=2 ∨ s%5=3))).card := by
  classical
  let F:=2^(2^t)+1
  let T:=Q.filter (fun r => r∣F ∧ r%5=3 ∧ r%3≠2)
  have child (r : ℕ) (h : r∈T) : ∃ s∈Q, ¬s∣F ∧ s∣r+1 ∧ (s%5=2 ∨ s%5=3) := by
    obtain ⟨hr,rd,r5,r3⟩:=Finset.mem_filter.mp h
    exact SevenCompositeSuccessors.successor ht qp hr rd r5 r3 E
  let f (r : ℕ) := if h : r∈T then (child r h).choose else 0
  have spec (r : ℕ) (h : r∈T) : f r∈Q ∧ ¬f r∣F ∧ f r∣r+1 ∧ (f r%5=2 ∨ f r%5=3) := by
    simpa only [f,dif_pos h] using (child r h).choose_spec
  obtain ⟨_,_,uniq,_⟩:=facts (fun q h => ⟨(qp q h).1,(qp q h).2.1⟩)
    (prime_dvd_prime_pow (e:=5) Nat.prime_three) E
  apply Finset.card_le_card_of_injOn (s:=T) f
  · intro r h
    obtain ⟨m,off,_,res⟩:=spec r h
    exact mem_filter.mpr ⟨m,off,res⟩
  · intro r hr u hu eq
    obtain ⟨m,_,d,_⟩:=spec r hr
    obtain ⟨p,n2,n3⟩:=qp _ m
    exact uniq (f r) p n2 (by simpa using n3) r (mem_filter.mp hr).1 u (mem_filter.mp hu).1
      d (eq ▸ (spec u hu).2.2.1)
end SevenCompositeMatching

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro t Q ht qp F E
  exact SevenCompositeMatching.bound ht qp E
