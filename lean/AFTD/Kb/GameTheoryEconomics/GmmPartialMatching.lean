import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GmmPartialAt

/-!
# gmm_partial_matching

Topic: social_choice   Node: 90d6a95060f9

Provenance: helper lemma. step towards gmm_deterministic_query_distortion

gmm_partial_matching n k v succ is the partial matching obtained by running all k-1 threshold levels of Mechanism 3.1; gmm_matching completes it to a permutation.
-/

/-- The partial matching `M_{k-1}` produced by the `k-1` threshold levels of Mechanism 3.1. -/
noncomputable def gmm_partial_matching (n k : ℕ) [Nonempty (Fin n)] (v : Fin n → Fin n → NNReal) (succ : Fin n → LinearOrder (Fin n)) : List (Fin n × Fin n) := gmm_partial_at n k v succ (k - 1)
