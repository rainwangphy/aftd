import AFTD.Prelude

/-!
# simple_graph_nonbacktracking_transition

Topic: graphs   Node: 70d9c4edb5ec

Provenance: formalization of a published result. Source: arXiv:2612.12817 Eq. (2.3)

For a finite simple graph G on vertex type V with decidable adjacency, the nonbacktracking transition probability between darts d1 and d2 is 1 / (G.degree d1.snd - 1) if d2.fst = d1.snd and d2 ≠ d1.symm, and 0 otherwise.
-/

/-- The transition probability between two darts for the nonbacktracking random walk. -/
noncomputable def simple_graph_nonbacktracking_transition {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d₁ d₂ : G.Dart) : ℝ := open Classical in if d₂.fst = d₁.snd ∧ d₂ ≠ d₁.symm then 1 / ((G.degree d₁.snd : ℝ) - 1) else 0
