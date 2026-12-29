import AFTD.Prelude
import AFTD.Kb.Tcs.SteinerOptVal
import AFTD.Kb.Tcs.SteinerLpVal
import AFTD.Kb.Tcs.SteinerForestInstance
import AFTD.Kb.Tcs.SteinerForestInstanceFintype
import AFTD.Kb.Tcs.SteinerForestInstanceDecidableEq

/-!
# steiner_forest_cut_lp_gap

Topic: approximation   Node: 7e3da20b8432

Provenance: formalization of a published result. Source: arXiv:1004.1917

For an integer demand k : ℕ, steiner_forest_cut_lp_gap k is defined as the real supremum sSup of the set { r : ℝ | ∃ (I : SteinerForestInstance), 0 < steiner_lp_val I.G I.c I.P k ∧ r = steiner_opt_val I.G I.c I.P k / steiner_lp_val I.G I.c I.P k }.
-/

open Classical in
/-- The integrality gap rho_k of the uniform-demand Steiner forest cut LP relaxation. -/
noncomputable def steiner_forest_cut_lp_gap (k : ℕ) : ℝ := sSup { r : ℝ | ∃ (I : SteinerForestInstance),
    open Classical in
    0 < steiner_lp_val I.G I.c I.P k ∧ r = steiner_opt_val I.G I.c I.P k / steiner_lp_val I.G I.c I.P k }
