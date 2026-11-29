import AFTD.Prelude
import AFTD.Kb.Tcs.QuantumWalkMatrix

/-!
# has_normalized_laplacian_pst

Topic: graphs   Node: 972f3cf6bd3f

Provenance: formalization of a published result. Source: arXiv:2611.28984 Sec. 2

A simple graph G admits perfect state transfer between distinct vertices a and b in the normalized-Laplacian model if there exist a real time t and a complex phase factor γ with ‖γ‖ = 1 such that U(t) e_a = γ e_b.
-/

/-- A simple graph admits perfect state transfer (PST) between distinct vertices a and b in the normalized Laplacian model. -/
def has_normalized_laplacian_pst {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Prop :=
  a ≠ b ∧ ∃ (t : ℝ) (γ : ℂ), ‖γ‖ = 1 ∧
    ∀ v : V, quantum_walk_matrix G t v a = if v = b then γ else 0
