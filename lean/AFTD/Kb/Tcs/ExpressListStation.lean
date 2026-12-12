import AFTD.Prelude
import AFTD.Kb.Tcs.ExpressListConfig

/-!
# express_list_station

Topic: data_structures   Node: f95a100c4520

Provenance: formalization of a published result. Source: arXiv:2612.15821 Definition 18

Given an ExpressListConfig cfg and an index j : Fin cfg.m, express_list_station cfg j is defined as the sum of cfg.g k over all indices k : Fin cfg.m strictly less than j (i.e. k.val < j.val).
-/

/-- Station phase p_j for station index j : Fin cfg.m, defined as the sum of gaps cfg.g k over all k < j. -/
def express_list_station (cfg : ExpressListConfig) (j : Fin cfg.m) : ℕ := ∑ k ∈ Finset.univ.filter (fun (k : Fin cfg.m) => k.val < j.val), cfg.g k
