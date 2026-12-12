import AFTD.Prelude
import AFTD.Kb.Tcs.ExpressListConfig
import AFTD.Kb.Tcs.ExpressListP

/-!
# express_list_b

Topic: data_structures   Node: b9604e81f6d2

Provenance: formalization of a published result. Source: arXiv:2612.15821 Definition 18

The number of bit phases B of an ExpressList configuration is the block length P minus the number of stations m.
-/

/-- The number of bit phases B of an ExpressList configuration, defined as P - m. -/
def express_list_b (cfg : ExpressListConfig) : ℕ := express_list_p cfg - cfg.m
