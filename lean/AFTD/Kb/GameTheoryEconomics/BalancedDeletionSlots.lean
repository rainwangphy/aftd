import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# balanced_deletion_slots

Topic: fair_division   Node: 09a0ff8bb672

Provenance: helper lemma. Helper for balanced_ef_one_one_arbitrary_valuations_exists (OP-3985, IN-3145), arXiv:2612.29275 §7. Recomputes demand using both deletions for each complete partition.

Slots a acceptable to agent i for a partition σ. Against each slot j one may delete at most one item of a and at most one of j simultaneously to make i weakly prefer a.
-/

noncomputable def balanced_deletion_slots {m n : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (σ : Fin m → Fin n) (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun a => ∀ j : Fin n, ∃ X ⊆ bundle_of σ a, ∃ Y ⊆ bundle_of σ j,
      X.card ≤ 1 ∧ Y.card ≤ 1 ∧ v i (bundle_of σ j \ Y) ≤ v i (bundle_of σ a \ X)
