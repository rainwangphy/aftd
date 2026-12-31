import AFTD.Prelude

/-!
# sfdm_alloc

Topic: fair_division   Node: 1d2d27ee4547

Provenance: helper lemma. step towards op_4761_partial_two_agents

The allocation of the 2k goods obtained from pair-orientation bits `b`: bit j true gives the even good of pair j to agent 0 and the odd good to agent 1, bit j false the reverse.
-/

/-- Allocation of the 2k goods induced by the pair-orientation bits b. -/
def sfdm_alloc {k : ℕ} (b : Fin k → Bool) : Fin (2*k) → Fin 2 :=
  fun g => if b ⟨g.val / 2, by omega⟩ = decide (g.val % 2 = 0) then 0 else 1
