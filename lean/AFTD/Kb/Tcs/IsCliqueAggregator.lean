import AFTD.Prelude

/-!
# is_clique_aggregator

Topic: algorithms   Node: 190b4ad5db05

Provenance: helper lemma. OP-3915, arXiv:2612.27179, Open Question 10 and Definition 1. Definition 1, represented by a list of vertex sets with each induced edge counted in both orientations.

A list L of vertex subsets is a clique aggregator for G at tolerance ε if every member S spans at least (1−ε) times |S| choose 2 edges and every clique of G is contained in some member. The sum of degrees within S counts twice the induced edge count. Repetitions in L are harmless.
-/

/-- A list L of vertex subsets is a clique aggregator for G at tolerance ε if every member S spans at least (1−ε) times |S| choose 2 edges and every clique of G is contained in some member. The sum of degrees within S counts twice the induced edge count. Repetitions in L are harmless. -/
def is_clique_aggregator {n : ℕ} (G : SimpleGraph (Fin n)) (ε : ℝ)
    (L : List (Finset (Fin n))) : Prop := by
  classical
  exact (∀ S ∈ L, (1 - ε) * S.card * (S.card - 1 : ℝ) ≤
    ∑ x ∈ S, ((S.filter (G.Adj x)).card : ℝ)) ∧
    ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → ∃ S ∈ L, K ⊆ S
