import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkNearHalfLollipopLower

/-!
# balanced_lollipop_hitting_index_lower_256

Topic: graphs   Node: 97cf8b1d0723

Provenance: helper lemma. Balanced-lollipop lower bound toward arXiv:2611.34295.

For every order at least eight, the lollipop with a ceiling-half clique has hitting-time index at least the fifth power of its order divided by 256.
-/

theorem balanced_lollipop_hitting_index_lower_256 (n : ℕ) (hn : 8 ≤ n) :
  (n : ℚ)^5 / 256 ≤ simple_walk_hitting_time_index
    (tree_attach_pendant_path (n - (n+1)/2) (⊤ : SimpleGraph (Fin ((n+1)/2))) ⟨0, by omega⟩) := by
  exact simple_walk_near_half_lollipop_lower n ((n+1)/2) (n-(n+1)/2) ⟨0, by omega⟩ hn (by omega) (by omega) (by omega)
