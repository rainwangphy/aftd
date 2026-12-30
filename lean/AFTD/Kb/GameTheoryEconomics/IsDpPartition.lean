import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# is_dp_partition

Topic: fair_division   Node: 25d83e0d7652

Provenance: formalization of a published result. Source: arXiv:2612.46071, Def. 7

An allocation σ of m indivisible chores to n agents is a discrete perfect partition for additive costs c if for every agent i and all bundles j and k, the absolute difference between agent i's valuation of bundle j and bundle k is at most the supremum over all chores e of agent i's cost c i e.
-/

/-- A partition is discrete perfect (DP) if for every agent the cost difference between any two bundles is at most the agent's maximum chore cost. -/
def is_dp_partition {m n : ℕ} (c : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) : Prop :=
  ∀ (i : Fin n) (j k : Fin n),
    |additive_valuation (c i) (bundle_of σ j) - additive_valuation (c i) (bundle_of σ k)| ≤
      ⨆ e : Fin m, c i e
