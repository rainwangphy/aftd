import AFTD.Prelude
import AFTD.Kb.Tcs.HasSubspaceCompatibleIncompatibleFamily
import AFTD.Kb.Tcs.PptQutritSteeredEffect
import AFTD.Kb.Tcs.PptQutritSteeredEffectIsValid
import AFTD.Kb.Tcs.PptQutritSteeredEffectIncompatible
import AFTD.Kb.Tcs.PptQutritSteeredEffectAllProperSubspacesCompatible

/-!
# subspace_incompatible_family_three_three

Topic: quantum   Node: 31a57729a7cf

Provenance: formalization of a published result. Source: arXiv:2610.37347, after Corollary 1

There exists a family of 3 binary measurements on C^3 that is incompatible on C^3 yet jointly measurable on every proper subspace of C^3, so has_subspace_compatible_incompatible_family 3 3 holds.
-/

/-- Three binary measurements on C^3 that are incompatible on C^3 yet jointly measurable on every proper subspace. -/
theorem subspace_incompatible_family_three_three : has_subspace_compatible_incompatible_family 3 3 := ⟨ppt_qutrit_steered_effect, ppt_qutrit_steered_effect_is_valid,
     ppt_qutrit_steered_effect_incompatible,
     ppt_qutrit_steered_effect_all_proper_subspaces_compatible⟩
