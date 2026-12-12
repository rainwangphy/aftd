import AFTD.Prelude
import AFTD.Kb.Tcs.ExpressListConfig

/-!
# express_list_p

Topic: data_structures   Node: 28f4b2849e93

Provenance: formalization of a published result. Source: arXiv:2612.15821 Definition 18

The block length P of an ExpressList configuration is the sum of its gaps g_j over all j : Fin m.
-/

/-- The block length P of an ExpressList configuration, defined as the sum of all gaps. -/
def express_list_p (cfg : ExpressListConfig) : ℕ := ∑ j : Fin cfg.m, cfg.g j
