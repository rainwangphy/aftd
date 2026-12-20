import AFTD.Prelude

/-!
# hypergraph_tau

Topic: combinatorics   Node: dd756422c937

Provenance: formalization of a published result. Source: arXiv:2612.27071

The covering number $\tau(\mathcal{F})$ of a hypergraph $\mathcal{F}$ is the minimum cardinality of a cover of $\mathcal{F}$, i.e., a set of vertices that intersects every hyperedge in $\mathcal{F}$.
-/

/-- The covering number tau(F) of a hypergraph F. -/
noncomputable def hypergraph_tau {V : Type*} [DecidableEq V] (F : Finset (Finset V)) : ℕ :=
  sInf {k | ∃ s : Finset V, (∀ f ∈ F, (s ∩ f).Nonempty) ∧ s.card = k}
