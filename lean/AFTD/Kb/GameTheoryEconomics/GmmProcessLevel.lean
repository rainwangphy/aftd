import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GmmProcessAgent

/-!
# gmm_process_level

Topic: social_choice   Node: fcb1c134e2c0

Provenance: helper lemma. step towards gmm_deterministic_query_distortion

At threshold tau, process the agents 0,1,...,n-1 in order, each by gmm_process_agent, starting from the partial matching M.
-/

/-- One threshold level of Mechanism 3.1: run `gmm_process_agent` over all agents in index order (the internal `processLevel`). -/
noncomputable def gmm_process_level (n : ℕ) [Nonempty (Fin n)] (v : Fin n → Fin n → NNReal) (succ : Fin n → LinearOrder (Fin n)) (τ : NNReal) (M : List (Fin n × Fin n)) : List (Fin n × Fin n) := (List.finRange n).foldl (gmm_process_agent n v succ τ) M
