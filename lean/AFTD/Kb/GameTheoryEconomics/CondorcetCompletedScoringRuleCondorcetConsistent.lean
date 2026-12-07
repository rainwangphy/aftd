import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetCompletedScoringRule
import AFTD.Kb.GameTheoryEconomics.IsCondorcetConsistent
import AFTD.Kb.GameTheoryEconomics.IsCondorcetWinner

/-!
# condorcet_completed_scoring_rule_condorcet_consistent

Topic: social_choice   Node: 1ec32ea88fa1

Provenance: helper lemma. arXiv:2611.26224

For any score parameter t and priority order on three alternatives, the Condorcet-completed scoring rule is Condorcet-consistent, selecting the Condorcet winner whenever one exists.
-/

private lemma condorcet_completed_scoring_rule_winner_unique
    {N A : Type*} [Fintype N] {P : N → LinearOrder A} {x y : A}
    (hx : is_condorcet_winner P x) (hy : is_condorcet_winner P y) : x = y := by
  classical
  by_contra hne
  have hxy : x ≠ y := hne
  have hyx : y ≠ x := fun h => hne h.symm
  have h1 : Fintype.card N < 2 * (Finset.univ.filter (fun i : N => (P i).lt y x)).card := hx y hyx
  have h2 : Fintype.card N < 2 * (Finset.univ.filter (fun i : N => (P i).lt x y)).card := hy x hxy
  have hdisj : Disjoint (Finset.univ.filter (fun i : N => (P i).lt y x))
                         (Finset.univ.filter (fun i : N => (P i).lt x y)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    exact absurd hi2 (@lt_asymm A (P i).toPartialOrder.toPreorder y x hi1)
  have hle : (Finset.univ.filter (fun i : N => (P i).lt y x)).card
           + (Finset.univ.filter (fun i : N => (P i).lt x y)).card ≤ Fintype.card N := by
    have hsub : (Finset.univ.filter (fun i : N => (P i).lt y x))
        ∪ (Finset.univ.filter (fun i : N => (P i).lt x y)) ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_univ] at hc
  omega

/-- The Condorcet-completed scoring rule is Condorcet-consistent. -/
theorem condorcet_completed_scoring_rule_condorcet_consistent
    {N A : Type*} [Fintype N] [Fintype A] [Nonempty A]
    (t : ℝ) (prio : LinearOrder A) :
    is_condorcet_consistent (condorcet_completed_scoring_rule N A t prio) := by
  intro P x hx
  classical
  unfold condorcet_completed_scoring_rule
  rw [dif_pos (show ∃ x : A, is_condorcet_winner P x from ⟨x, hx⟩)]
  exact condorcet_completed_scoring_rule_winner_unique (Classical.choose_spec _) hx
