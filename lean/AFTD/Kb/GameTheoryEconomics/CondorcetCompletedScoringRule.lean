import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsCondorcetWinner

/-!
# condorcet_completed_scoring_rule

Topic: social_choice   Node: aa5fe30067c3

Provenance: formalization of a published result. Source: arXiv:2611.26224; Black (1958)

For an electorate N and three alternatives A with a fixed priority order and real score parameter t, the Condorcet-completed scoring rule elects the unique strict pairwise-majority Condorcet winner if one exists, and otherwise elects the highest-priority alternative among those with maximal positional score under (1,t,0).
-/

/-- The Condorcet-completed scoring rule f_t with positional score (1,t,0) and tie-breaking by strict priority order. -/
noncomputable def condorcet_completed_scoring_rule (N : Type*) (A : Type*) [Fintype N] [Fintype A] [Nonempty A]
    (t : ℝ) (prio : LinearOrder A) (P : N → LinearOrder A) : A :=
  open Classical in
  let score : LinearOrder A → A → ℝ := fun L a =>
    let worse_count := (Finset.univ.filter (fun y => @LT.lt A L.toLT y a)).card
    if worse_count = 2 then 1 else if worse_count = 1 then t else 0
  let tot : A → ℝ := fun a => ∑ i : N, score (P i) a
  let is_max : A → Prop := fun a =>
    ∀ b : A, tot b < tot a ∨ (tot b = tot a ∧ @LE.le A prio.toLE b a)
  if h : ∃ x : A, is_condorcet_winner P x then Classical.choose h
  else if h' : ∃ a : A, is_max a then Classical.choose h'
  else Classical.choice inferInstance
