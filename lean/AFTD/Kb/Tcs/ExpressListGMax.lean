import AFTD.Prelude
import AFTD.Kb.Tcs.ExpressListConfig

/-!
# express_list_g_max

Topic: data_structures   Node: f7d19cb40996

Provenance: formalization of a published result. Source: arXiv:2612.15821 Definition 18

The maximum gap g_max of an ExpressList configuration is the supremum of the gaps g_j over all j : Fin m.
-/

/-- The maximum gap g_max of an ExpressList configuration. -/
def express_list_g_max (cfg : ExpressListConfig) : ℕ := Finset.univ.sup (fun j => cfg.g j)
