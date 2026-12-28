import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Game047022
import AFTD.Kb.GameTheoryEconomics.IsPartialBudgetary
import AFTD.Kb.GameTheoryEconomics.NotPartialBudgetaryOfNoSingleHeapR
import AFTD.Kb.GameTheoryEconomics.RightWinsFirst
import AFTD.Kb.GameTheoryEconomics.Op4230Prop84NotPartialBudgetary
import AFTD.Kb.GameTheoryEconomics.LeftWinsFirst

/-!
# op_4230_game_047_022_not_partial_budgetary

Topic: combinatorial_games   Node: 407bd30d9488

Provenance: formalization of a published result. Source: arXiv:2612.33204 Problem 8.1

The two-digit partizan octal game 0.47:0.22 from the list of 45 unresolved games in Problem 8.1 of arXiv:2612.33204 has no pair budget: ¬ IsPartialBudgetary game_047_022.
-/

private theorem op_4230_game_047_022_not_partial_budgetary_left_step_mono {M M' : Multiset ℕ+}
    (hs : game_step 0 4 5 M M') : game_step 0 4 7 M M' := by
  rcases hs with ⟨h, R, hmem, hopt, hEq⟩
  refine ⟨h, R, hmem, ?_, hEq⟩
  simp only [heap_options, Set.mem_ofPred_eq] at hopt ⊢
  norm_num at hopt ⊢
  rcases hopt with hA | hB | hC
  · exact Or.inl hA
  · exact Or.inr (Or.inl hB)
  · exact Or.inr (Or.inr (Or.inr hC))

private theorem op_4230_game_047_022_not_partial_budgetary_left_wins_mono {M : Multiset ℕ+}
    (h : LeftWinsFirst game_045_022 M) : LeftWinsFirst game_047_022 M := by
  induction h with
  | step M M' hstep hrest ih =>
      apply LeftWinsFirst.step M M' ?_ ?_
      · simp only [game_045_022, game_047_022] at *
        exact op_4230_game_047_022_not_partial_budgetary_left_step_mono hstep
      · intro M'' hr
        exact ih M'' hr

private theorem op_4230_game_047_022_not_partial_budgetary_not_right_wins_one :
    ¬ RightWinsFirst game_047_022 {1} := by
  intro h
  cases h with
  | step M M' hstep _ =>
    rcases hstep with ⟨h, R, hmem, hopt, _⟩
    simp only [Multiset.mem_singleton] at hmem
    subst h
    simp [heap_options, game_047_022] at hopt

/-- Game 0.47:0.22 has no pair budget. -/
theorem op_4230_game_047_022_not_partial_budgetary :
    ¬ IsPartialBudgetary game_047_022 := by
  apply not_partial_budgetary_of_no_single_heap_r
  intro b
  by_cases hb1 : b = 1
  · subst b
    intro hbad
    exact op_4230_game_047_022_not_partial_budgetary_not_right_wins_one hbad.2
  · have hb2 : 2 ≤ (b : ℕ) := by
      have hpos : 1 ≤ (b : ℕ) := b.pos
      have hne : (b : ℕ) ≠ 1 := by
        intro hv
        apply hb1
        apply PNat.coe_inj.mp
        simpa using hv
      omega
    intro hbad
    exact hbad.1 (op_4230_game_047_022_not_partial_budgetary_left_wins_mono
      (op_4230_prop_8_4_not_partial_budgetary_left_wins_single_of_two_le b hb2))
