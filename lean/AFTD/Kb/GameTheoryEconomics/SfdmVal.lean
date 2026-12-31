import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SfdmItemVal

/-!
# sfdm_val

Topic: fair_division   Node: 71fd2704c5aa

Provenance: helper lemma. step towards op_4761_partial_two_agents

Total weight `u` of the bundle held by agent `s` after the first `r` pairs have been allocated according to the bits `b`.
-/

/-- Weight of agent s's bundle of the first r pairs. -/
noncomputable def sfdm_val {k : ℕ} (u : Fin (2*k) → ℝ) (b : Fin k → Bool) (r : ℕ) (s : Fin 2) : ℝ :=
  ∑ j : Fin k, if j.val < r then sfdm_item_val u b s j else 0
