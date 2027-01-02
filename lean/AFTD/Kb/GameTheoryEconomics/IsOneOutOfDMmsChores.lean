import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ChoreMaximinShare
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# is_one_out_of_d_mms_chores

Topic: fair_division   Node: 85eb940e2842

Provenance: formalization of a published result. Source: arXiv:2612.50909, Def. 2

An allocation σ of m indivisible chores among n agents is 1-out-of-d MMS for additive cost functions c if every agent i receives a bundle whose additive cost according to c i is at most her 1-out-of-d chore maximin share chore_maximin_share d (c i).
-/

/-- An allocation is 1-out-of-d MMS if each agent's bundle cost is at most her 1-out-of-d maximin share. -/
def is_one_out_of_d_mms_chores {m n : ℕ} (d : ℕ) (c : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) : Prop :=
  ∀ i : Fin n, additive_valuation (c i) (bundle_of σ i) ≤ chore_maximin_share d (c i)
