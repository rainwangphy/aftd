import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SfdmVal

/-!
# sfdm_w0

Topic: fair_division   Node: a5222d08cf56

Provenance: helper lemma. step towards op_4761_partial_two_agents

Agent 0's envy score at stage `r`: the amount by which agent 0 values agent 1's bundle over her own.
-/

/-- Agent 0's envy of agent 1 at stage r. -/
noncomputable def sfdm_w0 {k : ℕ} (v : Fin 2 → Fin (2*k) → ℝ) (b : Fin k → Bool) (r : ℕ) : ℝ :=
  sfdm_val (v 0) b r 1 - sfdm_val (v 0) b r 0
