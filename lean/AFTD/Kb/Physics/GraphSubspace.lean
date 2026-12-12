import AFTD.Prelude

/-!
# graph_subspace

Topic: quantum_mechanics   Node: 9ffcb5db895d

Provenance: formalization of a published result. Source: arXiv:2608.03102, §III.2, Eq. (18)

The subspace L = {(x, Γx) : x in F_p^N} of (F_p^N) x (F_p^N) representing the graph state with adjacency matrix Γ.
-/

/-- The subspace {(x, Γx) : x ∈ F_p^N} associated to an adjacency matrix Γ. -/
def graph_subspace (p N : ℕ) [Fact p.Prime] (Γ : Matrix (Fin N) (Fin N) (ZMod p)) :
    Submodule (ZMod p) ((Fin N → ZMod p) × (Fin N → ZMod p)) := LinearMap.range (LinearMap.prod LinearMap.id (Matrix.toLin' Γ))
