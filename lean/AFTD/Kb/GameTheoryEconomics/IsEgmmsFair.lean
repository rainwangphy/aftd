import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsetMaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# is_egmms_fair

Topic: fair_division   Node: 835c782c33b3

Provenance: formalization of a published result. Source: scout/2612-28336-epistemic-pairwise-maximin-share-four-agents-and-beyond.md:622

An allocation is epistemic groupwise maximin share fair to agent i if there is a partition of the goods outside i's bundle into n - 1 parts such that for every subset J of these parts, i's bundle value is at least her (1 + |J|)-maximin share of the union of her bundle and the parts in J.
-/

/-- Epistemic groupwise maximin share (EGMMS) fairness for an agent under an allocation. -/
def is_egmms_fair {m n : ℕ} (v : Fin n → Finset (Fin m) → ℝ) (σ : Fin m → Fin n)
    (i : Fin n) : Prop :=
  ∃ C : Fin (n - 1) → Finset (Fin m),
    (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (C j₁) (C j₂)) ∧
    Finset.univ.biUnion C = Finset.univ \ bundle_of σ i ∧
    ∀ J : Finset (Fin (n - 1)),
      subset_maximin_share (v i) (1 + J.card) (bundle_of σ i ∪ J.biUnion C) ≤ v i (bundle_of σ i)
