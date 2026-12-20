import AFTD.Prelude
import AFTD.Kb.Tcs.IsCliqueAggregatorRat

/-!
# decidable_is_clique_aggregator_rat

Topic: algorithms   Node: c064136b43d7

Provenance: helper lemma. step towards twin_width_fpt_clique_aggregation

is_clique_aggregator_rat is a decidable predicate on finite data.
-/

/-- Decidability of the rational clique-aggregator predicate. -/
instance decidable_is_clique_aggregator_rat {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℚ) (L : List (Finset (Fin n))) : Decidable (is_clique_aggregator_rat G ε L) := by
  unfold is_clique_aggregator_rat
  infer_instance
