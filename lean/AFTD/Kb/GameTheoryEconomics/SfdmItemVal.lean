import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SfdmGood

/-!
# sfdm_item_val

Topic: fair_division   Node: d6c51eeebd3f

Provenance: helper lemma. step towards op_4761_partial_two_agents

Under the pair-orientation bits `b : Fin k → Bool` (bit true gives the first good of a pair to agent 0, false gives it to agent 1), the value the weight `u` assigns to the item that pair `j` hands to agent `s`.
-/

/-- Value of the item that bit `b j` hands to agent `s` in pair `j`. -/
noncomputable def sfdm_item_val {k : ℕ} (u : Fin (2*k) → ℝ) (b : Fin k → Bool) (s : Fin 2)
    (j : Fin k) : ℝ :=
  if s = 0 then (if b j then u (sfdm_good j 0) else u (sfdm_good j 1))
  else (if b j then u (sfdm_good j 1) else u (sfdm_good j 0))
