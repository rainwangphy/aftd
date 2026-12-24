import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionGrundyEqZeroIff
import AFTD.Kb.GameTheoryEconomics.SubtractionGrundy

/-!
# subtraction_losing_add_move_not_losing

Topic: combinatorial_games   Node: 2cacff6a6756

Provenance: helper lemma. arXiv:2612.36820, Section 3

For any finite subtraction set S ⊆ ℕ and position t ∈ ℕ with subtraction_grundy S t = 0, and any s ∈ S with 0 < s, the Sprague-Grundy value subtraction_grundy S (t + s) is non-zero.
-/

/-- Adding a positive legal move to a losing position always yields a winning position in a subtraction game. -/
theorem subtraction_losing_add_move_not_losing (S : Set ℕ) (hS : S.Finite) (t : ℕ)
    (ht : subtraction_grundy S t = 0) (s : ℕ) (hs : s ∈ S) (hs_pos : 0 < s) :
    subtraction_grundy S (t + s) ≠ 0 := by
  intro h
  have h_iff := (subtraction_grundy_eq_zero_iff S hS (t + s)).mp h
  have hs_le : s ≤ t + s := Nat.le_add_left s t
  have h_sub : t + s - s = t := Nat.add_sub_cancel_right t s
  have h_contra := h_iff s hs hs_pos hs_le
  rw [h_sub] at h_contra
  exact h_contra ht
