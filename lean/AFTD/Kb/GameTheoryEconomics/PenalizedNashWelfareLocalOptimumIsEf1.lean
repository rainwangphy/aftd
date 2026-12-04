import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MoveOptimalityRatioLe
import AFTD.Kb.GameTheoryEconomics.MoveOptimalitySumBound
import AFTD.Kb.GameTheoryEconomics.SocialChoiceFairDivisionIndivisibleAdditiveValuationToValuation
import AFTD.Kb.GameTheoryEconomics.SocialChoiceFairDivisionIndivisibleAdditiveValuation
import AFTD.Kb.GameTheoryEconomics.SocialChoiceFairDivisionIndivisibleAllocation
import AFTD.Kb.GameTheoryEconomics.SocialChoiceFairDivisionIndivisibleValuation
import AFTD.Kb.GameTheoryEconomics.SocialChoiceFairDivisionIndivisibleIsEF1

/-!
# penalized_nash_welfare_local_optimum_is_ef1

Topic: fair_division   Node: 6b36a1d03d17

Provenance: formalization of a published result. Source: arXiv:2612.02868 Lemma 3.2 -- The More You Get, the Less It Counts: Improved EFkX with EF1 via Penalized Nash Welfare

Let w be an additive valuation with non-negative item weights, and let X be an allocation of indivisible goods such that every agent i has strictly positive bundle valuation v_i(X_i) > 0. Suppose that for all distinct agents i and j, whenever |X_j| ≥ 2, every good g in X_j satisfies (1 + w.weight i g / v_i(X_i)) * (1 - w.weight j g / v_j(X_j)) ≤ 1. Then X is EF1 under w: for every pair of distinct agents i and j with X_j nonempty, there exists a good g in X_j such that v_i(X_j \ {g}) ≤ v_i(X_i).
-/

/-- Every positive allocation satisfying the penalized Nash welfare move-optimality condition is EF1. -/
theorem penalized_nash_welfare_local_optimum_is_ef1
    {N G : Type*} [DecidableEq G]
    (w : SocialChoice.FairDivision.Indivisible.AdditiveValuation N G)
    (hw : ∀ i g, 0 ≤ w.weight i g)
    (X : SocialChoice.FairDivision.Indivisible.Allocation N G)
    (hpos : ∀ i, 0 < w.toValuation.val i (X i))
    (hmove : ∀ i j, i ≠ j → 2 ≤ (X j).card → ∀ g ∈ X j,
      (1 + w.weight i g / w.toValuation.val i (X i)) *
      (1 - w.weight j g / w.toValuation.val j (X j)) ≤ 1) :
    SocialChoice.FairDivision.Indivisible.IsEF1 w.toValuation X := by
  intro i j hij hne
  obtain ⟨gmax, hgmax, hmax⟩ := Finset.exists_max_image (X j) (w.weight i) hne
  use gmax, hgmax
  by_cases hc : 2 ≤ (X j).card
  · -- Case 2 ≤ (X j).card
    have hbound : ∀ g ∈ X j,
        w.weight i g / w.toValuation.val i (X i) ≤
          (w.weight j g / w.toValuation.val j (X j)) *
            (1 + w.weight i gmax / w.toValuation.val i (X i)) := by
      intro g hg
      have hmove_g := hmove i j hij hc g hg
      have hratio := move_optimality_ratio_le (w.weight i g / w.toValuation.val i (X i))
        (w.weight j g / w.toValuation.val j (X j)) hmove_g
      apply le_trans hratio
      have hdiv : 0 ≤ w.weight j g / w.toValuation.val j (X j) :=
        div_nonneg (hw j g) (le_of_lt (hpos j))
      have hle : w.weight i g ≤ w.weight i gmax := hmax g hg
      have hA : 0 < w.toValuation.val i (X i) := hpos i
      gcongr
    have hBsum : ∑ g ∈ X j, w.weight j g = w.toValuation.val j (X j) := rfl
    have hsum := move_optimality_sum_bound (X j) gmax hgmax (w.weight i) (w.weight j)
      (w.toValuation.val i (X i)) (w.toValuation.val j (X j))
      (hpos i) (hpos j) hBsum hmax hbound
    exact hsum
  · -- Case (X j).card < 2
    have hcard : (X j).card = 1 := by
      have hpos' : 0 < (X j).card := Finset.Nonempty.card_pos hne
      omega
    have hdiff : X j \ {gmax} = ∅ := by
      rw [Finset.sdiff_singleton_eq_erase]
      rw [← Finset.card_eq_zero]
      rw [Finset.card_erase_of_mem hgmax, hcard]
    show (∑ g ∈ X j \ {gmax}, w.weight i g) ≤ w.toValuation.val i (X i)
    rw [hdiff, Finset.sum_empty]
    exact le_of_lt (hpos i)
