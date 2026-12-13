import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PrescribedQuotaChoreInstance
import AFTD.Kb.GameTheoryEconomics.QuotaSurplus
import AFTD.Kb.GameTheoryEconomics.HasQuotaWef1FpoAllocation

/-!
# PrescribedQuotaWEF1FPODecisionAlgorithm

Topic: fair_division   Node: 07658ea9a8c2

Provenance: formalization of a published result. Source: arXiv:2612.00556, Sec. 8

A structure PrescribedQuotaWEF1FPODecisionAlgorithm consisting of a function eval : PrescribedQuotaChoreInstance → Bool × ℕ, a function f : ℕ → ℕ, a proof f_computable : Computable f that f is computable, a step bound proof step_bound asserting ∃ C : ℕ, ∀ I : PrescribedQuotaChoreInstance, (eval I).2 ≤ f (quota_surplus I.q) * (I.n + I.m + 1) ^ C, and a soundness proof sound asserting ∀ I : PrescribedQuotaChoreInstance, (eval I).1 = true ↔ has_quota_wef1_fpo_allocation I.
-/

/-- A fixed-parameter tractable decision algorithm parameterized by quota surplus for prescribed-quota WEF1 and fPO chore allocation. -/
structure PrescribedQuotaWEF1FPODecisionAlgorithm where
  eval : PrescribedQuotaChoreInstance → Bool × ℕ
  f : ℕ → ℕ
  f_computable : Computable f
  step_bound : ∃ C : ℕ, ∀ I : PrescribedQuotaChoreInstance, (eval I).2 ≤ f (quota_surplus I.q) * (I.n + I.m + 1) ^ C
  sound : ∀ I : PrescribedQuotaChoreInstance, (eval I).1 = true ↔ has_quota_wef1_fpo_allocation I
