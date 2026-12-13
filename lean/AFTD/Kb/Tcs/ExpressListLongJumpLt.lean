import AFTD.Prelude
import AFTD.Kb.Tcs.ExpressListLongJump
import AFTD.Kb.Tcs.ExpressListP
import AFTD.Kb.Tcs.ExpressListStation
import AFTD.Kb.Tcs.ExpressListConfig

/-!
# express_list_long_jump_lt

Topic: data_structures   Node: 1c0eb59683af

Provenance: helper lemma. arXiv:2612.15821 Definition 18

For any ExpressList configuration cfg and any strictly positive node index s > 0, the long jump target express_list_long_jump cfg s is strictly less than s.
-/

/-- The long jump of any positive node is strictly smaller than the node itself. -/
theorem express_list_long_jump_lt (cfg : ExpressListConfig) (s : ℕ) (hs : 0 < s) : express_list_long_jump cfg s < s := by
  unfold express_list_long_jump
  cases h : List.find? (fun j => decide (express_list_station cfg j = s % express_list_p cfg)) (List.finRange cfg.m) with
  | none => simp only [h]; omega
  | some j => simp only [h]; omega
