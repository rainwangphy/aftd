import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GmmM0
import AFTD.Kb.GameTheoryEconomics.GmmProcessLevel
import AFTD.Kb.GameTheoryEconomics.GmmThreshold

/-!
# gmm_partial_at

Topic: social_choice   Node: 50db0e722817

Provenance: helper lemma. step towards gmm_deterministic_query_distortion

gmm_partial_at n k v succ m is the partial matching produced after running the first m threshold levels (thresholds tau_1, ..., tau_m) of Mechanism 3.1, starting from gmm_M0.
-/

/-- The state of Mechanism 3.1 after `m` threshold levels (the internal `M_partial` with `k-1` replaced by `m`). -/
noncomputable def gmm_partial_at (n k : ℕ) [Nonempty (Fin n)] (v : Fin n → Fin n → NNReal) (succ : Fin n → LinearOrder (Fin n)) (m : ℕ) : List (Fin n × Fin n) := (List.range m).foldl
    (fun M ℓ => gmm_process_level n v succ (gmm_threshold n k v succ (ℓ + 1)) M)
    (gmm_M0 n v succ)
