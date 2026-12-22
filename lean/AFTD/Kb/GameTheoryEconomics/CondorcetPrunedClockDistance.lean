import AFTD.Prelude

/-!
# condorcet_pruned_clock_distance

Topic: social_choice   Node: 24a0e5f3ade9

Provenance: helper lemma. OP-4157, IN-2563. Helper on the shared-branch route to the finite election problem at https://hexagonmath.org/pdf/2611.00898v1. The full proposed argument is in state/campaigns/condorcet_four_tools/pruned_gates.md.

For ordered cutoffs with each later cutoff strictly greater than eight times each earlier one plus e, counts of cutoffs above a and b differ by at most one whenever each argument is at most eight times the other plus e.
-/

open Finset
set_option maxHeartbeats 1100000

theorem condorcet_pruned_clock_distance {N : ℕ} (t : Fin N → ℕ) (e : ℕ)
    (sep : ∀ i j, i < j → 8*t i + e < t j)
    (a b : ℕ) (ha : a ≤ 8*b + e) (hb : b ≤ 8*a + e) :
    Nat.dist (univ.filter (fun i => a < t i)).card (univ.filter (fun i => b < t i)).card ≤ 1 := by
  classical
  let high (x : ℕ) := univ.filter (fun i => x < t i)
  have upper (x y : ℕ) (h : y ≤ 8*x + e) : (high x).card ≤ (high y).card + 1 := by
    let S := (high x) \ (high y)
    have hit (i) (hi : i ∈ S) : x < t i ∧ t i ≤ y := by
      simp only [S,high,mem_sdiff,mem_filter,mem_univ,true_and,not_lt] at hi
      exact hi
    have thin : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      have := hit i hi
      have := hit j hj
      rcases lt_trichotomy i j with hlt|eq|hgt
      · have := sep _ _ hlt
        omega
      · exact eq
      · have := sep _ _ hgt
        omega
    have incl : high x ⊆ high y ∪ S := by
      intro i hi
      by_cases hy : i ∈ high y
      · exact mem_union_left _ hy
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hy⟩)
    exact (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add_left thin _))
  change Nat.dist (high a).card (high b).card ≤ 1
  have p := upper a b hb
  have q := upper b a ha
  unfold Nat.dist
  omega
