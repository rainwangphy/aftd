import AFTD.Prelude
import AFTD.Kb.Tcs.HittingWeight
import AFTD.Kb.Tcs.MinimalHittingSets

/-!
# hitting_weight_empty

Topic: graphs   Node: 54c45605e9a8

Provenance: helper lemma. arXiv:2612.00371, Section 1

For any natural number s, the hitting weight of the empty family of finite sets (∅ : Finset (Finset α)) is equal to 1.
-/

/-- The hitting weight of the empty family is 1. -/
theorem hitting_weight_empty {α : Type*} [DecidableEq α] (s : ℕ) :
    hitting_weight s (∅ : Finset (Finset α)) = 1 := by
  have h_min : minimal_hitting_sets (∅ : Finset (Finset α)) = {∅} := by
    dsimp [minimal_hitting_sets]
    ext x
    simp
    intro hx S
    subst hx
    exact Finset.not_ssubset_empty S
  simp [hitting_weight, h_min]
