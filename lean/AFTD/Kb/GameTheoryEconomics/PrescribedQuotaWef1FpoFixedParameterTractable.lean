import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PrescribedQuotaChoreEncode
import AFTD.Kb.GameTheoryEconomics.HasQuotaWef1FpoAllocation
import AFTD.Kb.GameTheoryEconomics.QuotaSurplus
import AFTD.Kb.GameTheoryEconomics.PrescribedQuotaChoreInstance

/-!
# prescribed_quota_wef1_fpo_fixed_parameter_tractable

Topic: fair_division   Node: eedd2cd68d91

Provenance: formalization of a published result. Source: arXiv:2612.00556 (Computing Fair and Efficient Indivisible Chore Allocations with Bounded Surplus), Sec. 8: asks whether the dependence m^{S(q)} poly(n, m) of Theorem 4.1 can be improved to f(S(q)) poly(n, m). The paper asks the question without conjecturing an answer, so the property is recorded as a definition. The machine model (Mathlib's TM2), the bit encoding of instances and the reading of poly(n, m) as polynomial in the encoded input length are choices made here; the search version (output an allocation when one exists) is not part of this definition.

The proposition that prescribed-quota WEF1 and fPO chore allocation is fixed-parameter tractable parameterized by the quota surplus: there exist a finite multi-stack Turing machine tm (Mathlib's Turing.FinTM2) whose input and output stack alphabets are identified with Bool by equivalences ein and eout, a computable function f : ℕ → ℕ and an exponent C : ℕ such that for every instance I : PrescribedQuotaChoreInstance, the machine started on the word prescribed_quota_chore_encode I (letters mapped through ein.symm) halts with output the one-letter word [b] (mapped through eout.symm), where b is the truth value of has_quota_wef1_fpo_allocation I, within f (quota_surplus I.q) * (length of prescribed_quota_chore_encode I) ^ C steps (Turing.TM2OutputsInTime). This is the decision version: the machine is not asked to output an allocation. The time bound is polynomial in the length of the encoded instance, which is at least n + m + 2 and counts the bits of the rational costs and weights, with the factor f depending only on the surplus S(q).
-/

/-- The proposition that deciding the existence of a prescribed-quota WEF1 and fPO chore allocation is fixed-parameter tractable in the quota surplus, on Mathlib's multi-stack Turing machines. -/
def prescribed_quota_wef1_fpo_fixed_parameter_tractable : Prop := open scoped Classical in
  ∃ (tm : Turing.FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool)
    (f : ℕ → ℕ) (C : ℕ), Computable f ∧
    ∀ I : PrescribedQuotaChoreInstance,
      Nonempty (Turing.TM2OutputsInTime tm
        ((prescribed_quota_chore_encode I).map ein.symm)
        (some ([decide (has_quota_wef1_fpo_allocation I)].map eout.symm))
        (f (quota_surplus I.q) * (prescribed_quota_chore_encode I).length ^ C))
