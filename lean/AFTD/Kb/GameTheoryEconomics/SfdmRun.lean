import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SfdmStep

/-!
# sfdm_run

Topic: fair_division   Node: 6c5af0407e93

Provenance: helper lemma. step towards op_4761_partial_two_agents

An execution of the paired picking algorithm: starting at stage `r` from pair bits `b`, run `n` rounds, using the picking-order prescription `order : ℕ → Bool` for round `t` (true = agent 0 picks first).
-/

/-- Executions of the paired picking algorithm as functions of the picking-order prescription. -/
noncomputable def sfdm_run {k : ℕ} (v : Fin 2 → Fin (2*k) → ℝ) (order : ℕ → Bool) :
    ℕ → ℕ → (Fin k → Bool) → (Fin k → Bool) :=
  fun r n b =>
    Nat.rec b
      (fun N ih =>
        if h : r < k then
          sfdm_run v order (r + 1) N (sfdm_step v ⟨r, h⟩ (order r) b)
        else b) n
