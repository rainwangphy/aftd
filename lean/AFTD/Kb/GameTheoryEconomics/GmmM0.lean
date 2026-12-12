import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GmmIStar
import AFTD.Kb.GameTheoryEconomics.GmmTopItem

/-!
# gmm_M0

Topic: social_choice   Node: 9c3536969bc2

Provenance: helper lemma. step towards gmm_deterministic_query_distortion

The initial partial matching of Mechanism 3.1: the single edge (gmm_i_star, top item of gmm_i_star).
-/

/-- The initial partial matching: the first maximising agent matched to her top item (the internal `M0`). -/
noncomputable def gmm_M0 (n : ℕ) [Nonempty (Fin n)] (v : Fin n → Fin n → NNReal) (succ : Fin n → LinearOrder (Fin n)) : List (Fin n × Fin n) := [(gmm_i_star n v succ, gmm_top_item n (succ (gmm_i_star n v succ)))]
