import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringIsCoveredPair
import AFTD.Kb.Tcs.ColoringProfileOutput

/-!
# coloring_channel_uncovered_pair_output_eq

Topic: information   Node: e4c9fce3cd37

Provenance: helper lemma. arXiv:2612.27023 Theorem III.3 proof

Given a type α with decidable equality, a list calI of finite subsets of α, and elements a, b of α such that {a, b} is not covered by calI (¬ coloring_is_covered_pair calI a b), the profile output coloring_profile_output calI [a, b] equals coloring_profile_output calI [b, a].
-/

/-- If a pair of symbols is not covered, the two-symbol words [a, b] and [b, a] produce identical profile outputs. -/
theorem coloring_channel_uncovered_pair_output_eq {α : Type*} [DecidableEq α]
    (calI : List (Finset α)) (a b : α) (hcov : ¬ coloring_is_covered_pair calI a b) :
    coloring_profile_output calI [a, b] = coloring_profile_output calI [b, a] := by
  unfold coloring_profile_output
  apply List.map_congr_left
  intro I hI
  have hnot : ¬ (a ∈ I ∧ b ∈ I) := by
    intro h
    exact hcov ⟨I, hI, h.1, h.2⟩
  by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
  · exact (hnot ⟨ha, hb⟩).elim
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
