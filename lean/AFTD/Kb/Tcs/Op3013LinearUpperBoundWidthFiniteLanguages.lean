import AFTD.Prelude
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.LanguageWidth
import AFTD.Kb.Tcs.Op3013MissingMarkerCover
import AFTD.Kb.Tcs.Op3013MarkerReduction
import AFTD.Kb.Tcs.Op3013EarlyMarkerCover
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013FullPathLongTailCover

/-!
# op_3013_linear_upper_bound_width_finite_languages

Topic: automata   Node: 601a722bd3e9

Provenance: formalization of a published result. Source: arXiv:2612.05989 Section 5

There exists a real constant C > 0 such that for every finite type α and every finite composite language L over α, the width of L as a real number is at most C * (myhill_nerode_index L : ℝ).
-/

/-- Open problem OP-3013: Linear upper bound for the width of composite finite languages (arXiv:2612.05989 Section 5). -/
theorem op_3013_linear_upper_bound_width_finite_languages : ∃ C : ℝ, 0 < C ∧ ∀ (α : Type) [Finite α] (L : Language α), (L : Set (List α)).Finite → is_composite_language L → (language_width L : ℝ) ≤ C * (myhill_nerode_index L : ℝ) := by
  obtain ⟨C, missing⟩ := op_3013_missing_marker_cover
  exact op_3013_marker_reduction C missing
