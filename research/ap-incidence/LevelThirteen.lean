import Bridge

/- The counting bijection is by @asher-lanzone, ap-point-degrees, commit
   a17086301ab33afee9c425c8db7ebf2ee3f9cd05. Points are indexed from zero. -/
namespace APDegree

def sites13 : Finset ℕ :=
  [22440,22441,22442,22443,22450,22451,22452,22453,22454,22455,
   22456,22457,22458,22459,22460,22461,22462,22468,22469,
   29542,29543,29549,29550,29551,29552,29553,29554,29555,29556,
   29557,29558,29559,29560,29561,29568,29569,29570,29571].toFinset

theorem thirteen_witness :
    38 ≤ ((Finset.range 52012).filter
      (fun x => (progressionsThrough 52011 6 x).card = 37711)).card := by
  have h : ∀ x ∈ sites13, x < 52012 ∧ degree 52011 6 x = 37711 := by decide
  have card : sites13.card = 38 := by decide
  rw [← card]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hr, hd⟩ := h x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,
    (card_progressionsThrough (by decide) (by omega)).trans hd⟩

theorem thirty_six_fails :
    ¬ ∀ N v : ℕ, ((Finset.range (N+1)).filter
      (fun x => (progressionsThrough N 6 x).card = v)).card ≤ 36 := by
  intro h
  exact (by decide : ¬ (38 ≤ 36)) (thirteen_witness.trans (h 52011 37711))

#print axioms thirteen_witness
#print axioms thirty_six_fails
end APDegree
