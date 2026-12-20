import AFTD.Prelude
import AFTD.Kb.Tcs.TwinWidthCandidateLists
import AFTD.Kb.Tcs.DecidableIsCliqueAggregatorRat
import AFTD.Kb.Tcs.IsCliqueAggregatorRat

/-!
# twin_width_clique_aggregator_search

Topic: algorithms   Node: 35d5ea47d83a

Provenance: helper lemma. step towards twin_width_fpt_clique_aggregation

Exhaustive search over all lists of B subsets of Fin n for the first one that is a (1/q)-aggregator, using the decidable rational mirror of the aggregator predicate. Returns none if no such list exists.
-/

/-- Exhaustive computable search for a (1/q)-clique aggregator of length B. -/
def twin_width_clique_aggregator_search (n B q : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Option (List (Finset (Fin n))) := (twin_width_candidateLists n B).find? fun L =>
  decide (is_clique_aggregator_rat G (1 / (q : ℚ)) L)
