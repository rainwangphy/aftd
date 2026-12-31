import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SfdmW0
import AFTD.Kb.GameTheoryEconomics.SfdmW1

/-!
# sfdm_W

Topic: fair_division   Node: d19c9ec36ffe

Provenance: helper lemma. step towards op_4761_partial_two_agents

The cycle weight `W` of the partial allocation at stage `r`: the sum of the two envy scores; `W ≤ 0` is the envy-freeability condition for two agents.
-/

/-- Cycle weight of the partial pair allocation at stage r. -/
noncomputable def sfdm_W {k : ℕ} (v : Fin 2 → Fin (2*k) → ℝ) (b : Fin k → Bool) (r : ℕ) : ℝ :=
  sfdm_w0 v b r + sfdm_w1 v b r
