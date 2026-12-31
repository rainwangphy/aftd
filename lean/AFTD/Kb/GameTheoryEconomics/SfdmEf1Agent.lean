import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SfdmOther
import AFTD.Kb.GameTheoryEconomics.SfdmVal
import AFTD.Kb.GameTheoryEconomics.SfdmItemVal

/-!
# sfdm_ef1_agent

Topic: fair_division   Node: 75520172fb53

Provenance: helper lemma. step towards op_4761_partial_two_agents

Agent `s` is EF1-satisfied with respect to weight `u` at stage `r` if her bundle is worth at least the other bundle, or after removing the single good of some pair from the other bundle.
-/

/-- EF1 condition for agent s against the other agent at stage r. -/
def sfdm_ef1_agent {k : ℕ} (u : Fin (2*k) → ℝ) (b : Fin k → Bool) (r : ℕ) (s : Fin 2) : Prop :=
  sfdm_val u b r (sfdm_other s) ≤ sfdm_val u b r s ∨
    ∃ j : Fin k, j.val < r ∧
      sfdm_val u b r (sfdm_other s) - sfdm_item_val u b (sfdm_other s) j ≤ sfdm_val u b r s
