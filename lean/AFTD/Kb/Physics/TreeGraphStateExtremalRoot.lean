import AFTD.Prelude
import AFTD.Kb.Physics.TreeGraphStateXAmplitude
import AFTD.Kb.Physics.TreeGraphStateExtremalGraph
import AFTD.Kb.Physics.TreeGraphStateExtremalTilts

/-!
# tree_graph_state_extremal_root

Topic: quantum_mechanics   Node: f514ae54daf8

Provenance: formalization of a published result. Source: arXiv:2612.15830; OP-3622

For a natural number n, the extremal root tree_graph_state_extremal_root n is the infimum in ℝ of all positive real numbers t ≤ 1 such that the extremal amplitude F_{D_n}(b_n(t)) equals 0.
-/

/-- The smallest positive root r_n ≤ 1 of F_{D_n}(b_n(t)) = 0. -/
noncomputable def tree_graph_state_extremal_root (n : ℕ) : ℝ := sInf {t : ℝ | 0 < t ∧ t ≤ 1 ∧
    tree_graph_state_x_amplitude (tree_graph_state_extremal_graph n)
      (tree_graph_state_extremal_tilts n t) = 0}
