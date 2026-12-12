import AFTD.Prelude
import AFTD.Kb.Tcs.EdgeBoundary

/-!
# edgeExpansion

Topic: graphs   Node: 9c740f4d5377

Provenance: formalization of a published result. Source: arXiv:2612.17153, Section 4, Lemma 4.1

Given a finite simple graph G on vertex type V, the edge expansion h(G) is the infimum sInf of the set of real numbers r such that there exists a finset S : Finset V with 0 < S.card and 2 * S.card ≤ Fintype.card V such that r = ((edgeBoundary G S).card : ℝ) / S.card.
-/

/-- The edge expansion h(G) of a finite simple graph G. -/
noncomputable def edgeExpansion {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sInf { r : ℝ | ∃ S : Finset V, 0 < S.card ∧ 2 * S.card ≤ Fintype.card V ∧ r = ((edgeBoundary G S).card : ℝ) / (S.card : ℝ) }
