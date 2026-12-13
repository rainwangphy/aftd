import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsWef1ChoreAllocation
import AFTD.Kb.GameTheoryEconomics.IsFpoChores
import AFTD.Kb.GameTheoryEconomics.PrescribedQuotaChoreInstance

/-!
# has_quota_wef1_fpo_allocation

Topic: fair_division   Node: 6b1fc1f1a8c4

Provenance: formalization of a published result. Source: arXiv:2612.00556, Sec. 4

For an instance I : PrescribedQuotaChoreInstance, there exists an allocation σ : Fin I.m → Fin I.n such that every agent i : Fin I.n receives exactly I.q i chores, σ is WEF1 for I.α and I.c, and σ is fPO for I.c.
-/

/-- There exists an allocation respecting the quota vector q that is both WEF1 and fPO. -/
def has_quota_wef1_fpo_allocation (I : PrescribedQuotaChoreInstance) : Prop := ∃ σ : Fin I.m → Fin I.n, (∀ i, (bundle_of σ i).card = I.q i) ∧ is_wef1_chore_allocation I.α I.c σ ∧ is_fpo_chores I.c σ
