import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SfdmW0
import AFTD.Kb.GameTheoryEconomics.SfdmW1

/-!
# sfdm_order_ok

Topic: fair_division   Node: 6e6221263f45

Provenance: helper lemma. step towards op_4761_partial_two_agents

The picking order `π` (true = agent 0 picks first in the round) respects the envy graph: an agent who strictly envies the other picks first.
-/

/-- Picking order is a topological order of the two-agent subjective envy graph. -/
def sfdm_order_ok {k : ℕ} (v : Fin 2 → Fin (2*k) → ℝ) (b : Fin k → Bool) (r : ℕ)
    (π : Bool) : Prop :=
  (0 < sfdm_w0 v b r → π = true) ∧ (0 < sfdm_w1 v b r → π = false)
