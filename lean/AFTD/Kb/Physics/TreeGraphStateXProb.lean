import AFTD.Prelude
import AFTD.Kb.Physics.TreeGraphStateXAmplitude

/-!
# tree_graph_state_x_prob

Topic: quantum_mechanics   Node: 578765cd1f57

Provenance: formalization of a published result. Source: arXiv:2602.03605, §2

For a finite simple graph T on vertex set V and local measurement parameters z : V → ℂ, the all-selected-outcomes probability P_T(z) on the CZ graph state is the real number |F_T(z)|² / (4^|V| ∏_{i ∈ V} (1 + |z_i|²)).
-/

open scoped Classical in
/-- The all-selected-outcomes probability P_T(z) on the CZ graph state with local tilts z. -/
noncomputable def tree_graph_state_x_prob {V : Type*} [Fintype V]
    (T : SimpleGraph V) (z : V → ℂ) : ℝ := Complex.normSq (tree_graph_state_x_amplitude T z) /
    (((4 : ℝ) ^ Fintype.card V) * ∏ i : V, (1 + Complex.normSq (z i)))
