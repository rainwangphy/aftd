import AFTD.Prelude
import AFTD.Kb.Tcs.ExpressListLongJump
import AFTD.Kb.Tcs.ExpressListConfig

/-!
# express_list_adj

Topic: data_structures   Node: d69647f110b9

Provenance: formalization of a published result. Source: arXiv:2612.15821 Definition 18

In an ExpressList of capacity n with configuration cfg, there is a directed hop from node u to node v if 0 < u.val and either v.val = u.val - 1 (a short hop) or v.val = express_list_long_jump cfg u.val (a long jump).
-/

/-- Directed back-reference edges in an ExpressList: each positive node u has a short hop to u - 1 and a long jump to LJ(u). -/
def express_list_adj (cfg : ExpressListConfig) (n : ℕ) (u v : Fin n) : Prop := 0 < u.val ∧ (v.val = u.val - 1 ∨ v.val = express_list_long_jump cfg u.val)
