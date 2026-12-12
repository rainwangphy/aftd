import AFTD.Prelude
import AFTD.Kb.Tcs.ExpressListConfig
import AFTD.Kb.Tcs.ExpressListStation

/-!
# express_list_is_station

Topic: data_structures   Node: b0bc96ebdab2

Provenance: formalization of a published result. Source: arXiv:2612.15821 Definition 18

A phase k is a station in an ExpressList configuration if k equals express_list_station cfg j for some station index j : Fin cfg.m.
-/

/-- Predicate asserting that phase k is a station in an ExpressList configuration. -/
def express_list_is_station (cfg : ExpressListConfig) (k : ℕ) : Prop := ∃ j : Fin cfg.m, express_list_station cfg j = k
