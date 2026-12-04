import AFTD.Prelude
import AFTD.Kb.Tcs.DirectedWeightedDist

/-!
# vertex_weighted_burning_number

Topic: graphs   Node: 8afe1e2e8743

Provenance: formalization of a published result. Source: arXiv:2612.02839 Definition 2.1 & Lemma 2.5

For a simple graph G on vertex type V and vertex weights w : V → ℕ+, the vertex-weighted burning number vertex_weighted_burning_number G w is the infimum in ℕ of all B : ℕ such that there exists a sequence of sources x : Fin B → V covering every vertex v : V, in the sense that there exists i : Fin B with directed_weighted_dist G w (x i) v ≤ (B - 1 - i.val : ℕ∞).
-/

/-- The vertex-weighted burning number of a graph G with vertex weights w. -/
noncomputable def vertex_weighted_burning_number {V : Type*} (G : SimpleGraph V) (w : V → ℕ+) : ℕ := sInf { B : ℕ | ∃ x : Fin B → V, ∀ v : V, ∃ i : Fin B, directed_weighted_dist G w (x i) v ≤ (B - 1 - i.val : ℕ∞) }
