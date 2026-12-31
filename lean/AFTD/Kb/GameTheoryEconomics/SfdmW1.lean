import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SfdmVal

/-!
# sfdm_w1

Topic: fair_division   Node: e1fee4ea4cae

Provenance: helper lemma. step towards op_4761_partial_two_agents

Agent 1's envy score at stage `r`: the amount by which agent 1 values agent 0's bundle over her own.
-/

/-- Agent 1's envy of agent 0 at stage r. -/
noncomputable def sfdm_w1 {k : ℕ} (v : Fin 2 → Fin (2*k) → ℝ) (b : Fin k → Bool) (r : ℕ) : ℝ :=
  sfdm_val (v 1) b r 0 - sfdm_val (v 1) b r 1
