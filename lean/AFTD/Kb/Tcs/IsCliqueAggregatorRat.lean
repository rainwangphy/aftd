import AFTD.Prelude

/-!
# is_clique_aggregator_rat

Topic: algorithms   Node: 7dbd6f0e4310

Provenance: helper lemma. step towards twin_width_fpt_clique_aggregation

The rational-precision mirror of is_clique_aggregator: every member S spans at least (1-ε)|S|(|S|-1) twice-counted degrees within S, and every clique is contained in some member, with ε a rational and adjacency decidable.
-/

/-- Decidable rational-arithmetic mirror of is_clique_aggregator. -/
def is_clique_aggregator_rat {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℚ) (L : List (Finset (Fin n))) : Prop := (∀ S ∈ L, (1 - ε) * (S.card : ℚ) * ((S.card : ℚ) - 1) ≤
    ∑ x ∈ S, ((S.filter (G.Adj x)).card : ℚ)) ∧
  (∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → ∃ S ∈ L, K ⊆ S)
