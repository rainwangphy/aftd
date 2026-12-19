import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsetMaximinShare
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.ValueRemainingAfterDeletingGoods

/-!
# subset_maximin_share_univ

Topic: fair_division   Node: f57b3799a98c

Provenance: helper lemma. folklore

When S is the full set of goods Finset.univ, the subset maximin share among n parts coincides with the maximin share among n agents.
-/

/-- The subset maximin share on the entire set of goods equals the standard maximin share. -/
theorem subset_maximin_share_univ {m : ℕ} (v : Finset (Fin m) → ℝ) (n : ℕ) :
    subset_maximin_share v n Finset.univ = maximin_share v n := by first | exact value_remaining_after_deleting_goods | (apply value_remaining_after_deleting_goods <;> assumption) | (apply value_remaining_after_deleting_goods <;> simp_all) | simpa using value_remaining_after_deleting_goods | (simp only [maximin_share, subset_maximin_share] at *; first | exact value_remaining_after_deleting_goods | (apply value_remaining_after_deleting_goods <;> assumption) | (apply value_remaining_after_deleting_goods <;> simp_all) | simpa using value_remaining_after_deleting_goods)
