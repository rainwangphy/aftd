import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SfdmGood
import AFTD.Kb.GameTheoryEconomics.SfdmW0
import AFTD.Kb.GameTheoryEconomics.SfdmW1

/-!
# sfdm_step

Topic: fair_division   Node: e035c6c721d0

Provenance: helper lemma. step towards op_4761_partial_two_agents

One round of the paired picking algorithm on pair `j`: the agent named by `π` picks first and takes her preferred good of the pair (the other agent gets the remaining good); if afterwards both agents strictly envy each other, the two partial bundles are exchanged.
-/

/-- One picking round on the j-th pair, followed by the envy swap when both agents envy each other. -/
noncomputable def sfdm_step {k : ℕ} (v : Fin 2 → Fin (2*k) → ℝ) (j : Fin k) (π : Bool)
    (b : Fin k → Bool) : Fin k → Bool :=
  let p : Bool :=
    if π then decide (v 0 (sfdm_good j 1) ≤ v 0 (sfdm_good j 0))
    else decide (v 1 (sfdm_good j 0) < v 1 (sfdm_good j 1))
  let b1 : Fin k → Bool := Function.update b j p
  if 0 < sfdm_w0 v b1 (j.val + 1) ∧ 0 < sfdm_w1 v b1 (j.val + 1) then
    fun i : Fin k => if i.val ≤ j.val then !(b1 i) else b1 i
  else b1
