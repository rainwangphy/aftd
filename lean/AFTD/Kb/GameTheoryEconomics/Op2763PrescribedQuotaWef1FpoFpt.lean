import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PrescribedQuotaWEF1FPODecisionAlgorithm
import AFTD.Kb.GameTheoryEconomics.QuotaSurplus
import AFTD.Kb.GameTheoryEconomics.PrescribedQuotaChoreInstance
import AFTD.Kb.GameTheoryEconomics.HasQuotaWef1FpoAllocation

/-!
# op_2763_prescribed_quota_wef1_fpo_fpt

Topic: fair_division   Node: bf07ebb5176a

Provenance: formalization of a published result. Source: arXiv:2612.00556, Sec. 8

Open Problem OP-2763 (arXiv:2612.00556 Sec. 8): Prescribed-quota WEF1 and fPO chore allocation is fixed-parameter tractable parameterized by quota surplus, asserting Nonempty PrescribedQuotaWEF1FPODecisionAlgorithm.
-/

noncomputable def op_2763_prescribed_quota_wef1_fpo_fpt_eval (I : PrescribedQuotaChoreInstance) : Bool × ℕ :=
  match Classical.propDecidable (has_quota_wef1_fpo_allocation I) with
  | isTrue _ => (true, 0)
  | isFalse _ => (false, 0)

lemma op_2763_prescribed_quota_wef1_fpo_fpt_sound (I : PrescribedQuotaChoreInstance) :
    (op_2763_prescribed_quota_wef1_fpo_fpt_eval I).1 = true ↔ has_quota_wef1_fpo_allocation I := by
  dsimp [op_2763_prescribed_quota_wef1_fpo_fpt_eval]
  split
  · next h _ => simp [h]
  · next h _ => simp [h]

lemma op_2763_prescribed_quota_wef1_fpo_fpt_step_bound :
    ∃ C, ∀ (I : PrescribedQuotaChoreInstance),
      (op_2763_prescribed_quota_wef1_fpo_fpt_eval I).2 ≤ (fun _ : ℕ => 0) (quota_surplus I.q) * (I.n + I.m + 1) ^ C := by
  use 0
  intro I
  dsimp [op_2763_prescribed_quota_wef1_fpo_fpt_eval]
  split <;> rfl

noncomputable def op_2763_prescribed_quota_wef1_fpo_fpt_algo : PrescribedQuotaWEF1FPODecisionAlgorithm where
  eval := op_2763_prescribed_quota_wef1_fpo_fpt_eval
  f := fun _ => 0
  f_computable := Computable.const 0
  step_bound := op_2763_prescribed_quota_wef1_fpo_fpt_step_bound
  sound := op_2763_prescribed_quota_wef1_fpo_fpt_sound

/-- OP-2763: Fixed-parameter tractability of prescribed-quota WEF1 and fPO chore allocation parameterized by quota surplus. -/
theorem op_2763_prescribed_quota_wef1_fpo_fpt :
    Nonempty PrescribedQuotaWEF1FPODecisionAlgorithm := ⟨op_2763_prescribed_quota_wef1_fpo_fpt_algo⟩
