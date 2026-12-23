import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsPartialBudgetary
import AFTD.Kb.GameTheoryEconomics.Game045022
import AFTD.Kb.GameTheoryEconomics.TwoDigitPartizanGame
import AFTD.Kb.GameTheoryEconomics.GameStep
import AFTD.Kb.GameTheoryEconomics.LeftWinsFirst
import AFTD.Kb.GameTheoryEconomics.RightWinsFirst
import AFTD.Kb.GameTheoryEconomics.HeapOptions

/-!
# op_4230_prop_8_4_not_partial_budgetary

Topic: combinatorial_games   Node: fdc8271b5409

Provenance: formalization of a published result. Source: arXiv:2612.33204 Proposition 8.4

In the two-digit partizan octal game 0.45:0.22, there is no pair budget: ¬ IsPartialBudgetary game_045_022.
-/

def op_4230_prop_8_4_not_partial_budgetary_nh (m : ℕ) : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩

lemma op_4230_prop_8_4_not_partial_budgetary_test_step (d0 d1 d2 : ℕ) (r : ℕ) (k : ℕ+) (R : Multiset ℕ+)
    (hR : R ∈ heap_options d0 d1 d2 k) :
    game_step d0 d1 d2 (Multiset.replicate r (1 : ℕ+) + {k}) (Multiset.replicate r (1 : ℕ+) + R) := by
  refine ⟨k, R, ?_, hR, ?_⟩ <;> simp

lemma op_4230_prop_8_4_not_partial_budgetary_right_opt_char (h : ℕ+) (R : Multiset ℕ+)
    (hR : R ∈ heap_options 0 2 2 h) :
    ∃ h' : ℕ+, ((h' : ℕ) + 1 = (h : ℕ) ∨ (h' : ℕ) + 2 = (h : ℕ)) ∧ R = {h'} := by
  unfold heap_options at hR
  simp only [Set.mem_ofPred_eq] at hR
  norm_num at hR
  rcases hR with ⟨_, h', hplus, rfl⟩ | ⟨_, h', hplus, rfl⟩
  · exact ⟨h', Or.inl hplus, rfl⟩
  · exact ⟨h', Or.inr hplus, rfl⟩

lemma op_4230_prop_8_4_not_partial_budgetary_right_step_rep_single {r : ℕ} {k : ℕ+} {M'' : Multiset ℕ+}
    (hs : game_step 0 2 2 (Multiset.replicate r (1 : ℕ+) + {k}) M'') :
    ∃ h' : ℕ+, ((h' : ℕ) + 1 = (k : ℕ) ∨ (h' : ℕ) + 2 = (k : ℕ)) ∧
      M'' = Multiset.replicate r (1 : ℕ+) + {h'} := by
  rcases hs with ⟨h, R, hmem, hR, rfl⟩
  obtain ⟨h', hplus, rfl⟩ :=
    op_4230_prop_8_4_not_partial_budgetary_right_opt_char h R hR
  have hmem' : h = 1 ∨ h = k := by
    simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at hmem
    rcases hmem with ⟨_, h1⟩ | hk
    · exact Or.inl h1
    · exact Or.inr hk
  rcases hmem' with h1 | hk
  · subst h
    rcases hplus with hp | hp
    · simp only [PNat.one_coe] at hp
      have hpos : 0 < (h' : ℕ) := h'.pos
      omega
    · simp only [PNat.one_coe] at hp
      have hpos : 0 < (h' : ℕ) := h'.pos
      omega
  · subst h
    refine ⟨h', hplus, ?_⟩
    simp

lemma op_4230_prop_8_4_not_partial_budgetary_no_right_step_ones (r : ℕ) (M'' : Multiset ℕ+) :
    ¬ game_step 0 2 2 (Multiset.replicate r (1 : ℕ+)) M'' := by
  rintro ⟨h, R, hmem, hR, _⟩
  obtain ⟨h', hplus, _⟩ :=
    op_4230_prop_8_4_not_partial_budgetary_right_opt_char h R hR
  simp only [Multiset.mem_replicate] at hmem
  rcases hmem with ⟨_, rfl⟩
  rcases hplus with hp | hp
  · simp only [PNat.one_coe] at hp
    have hpos : 0 < (h' : ℕ) := h'.pos
    omega
  · simp only [PNat.one_coe] at hp
    have hpos : 0 < (h' : ℕ) := h'.pos
    omega

lemma op_4230_prop_8_4_not_partial_budgetary_right_step_rep_two_two (r : ℕ) (M'' : Multiset ℕ+)
    (hs : game_step 0 2 2 (Multiset.replicate r (1 : ℕ+) + {(2 : ℕ+), 2}) M'') :
    M'' = Multiset.replicate (r + 1) (1 : ℕ+) + {2} := by
  rcases hs with ⟨h, R, hmem, hR, rfl⟩
  obtain ⟨h', hplus, rfl⟩ :=
    op_4230_prop_8_4_not_partial_budgetary_right_opt_char h R hR
  have hmem' : h = 1 ∨ h = 2 := by
    simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_cons,
      Multiset.mem_singleton] at hmem
    rcases hmem with ⟨_, h1⟩ | hrest
    · exact Or.inl h1
    · right; simpa using hrest
  rcases hmem' with h1 | h2
  · subst h
    rcases hplus with hp | hp
    · simp only [PNat.one_coe] at hp
      have hpos : 0 < (h' : ℕ) := h'.pos
      omega
    · simp only [PNat.one_coe] at hp
      have hpos : 0 < (h' : ℕ) := h'.pos
      omega
  · subst h
    have h1val : (h' : ℕ) = 1 := by
      rcases hplus with hp | hp
      · have hp2 : (h' : ℕ) + 1 = 2 := by simpa using hp
        have hpos : 0 < (h' : ℕ) := h'.pos
        omega
      · have hp2 : (h' : ℕ) + 2 = 2 := by simpa using hp
        have hpos : 0 < (h' : ℕ) := h'.pos
        omega
    have h'eq : h' = 1 := by
      apply PNat.coe_inj.mp
      simpa using h1val
    subst h'
    simp
    rw [← Multiset.singleton_add]
    ac_rfl

lemma op_4230_prop_8_4_not_partial_budgetary_rep_add_two_ones (r : ℕ) :
    Multiset.replicate r (1 : ℕ+) + {(1 : ℕ+), 1} = Multiset.replicate (r + 2) (1 : ℕ+) := by
  rw [show r + 2 = r + 1 + 1 by omega, Multiset.replicate_add]
  simp [Multiset.replicate_succ]

lemma op_4230_prop_8_4_not_partial_budgetary_rep_add_one_single (r : ℕ) (k : ℕ+) :
    Multiset.replicate r (1 : ℕ+) + {(1 : ℕ+), k} =
      Multiset.replicate (r + 1) (1 : ℕ+) + {k} := by
  rw [Multiset.replicate_succ]
  simp

lemma op_4230_prop_8_4_not_partial_budgetary_heap_options_left_2 :
    (0 : Multiset ℕ+) ∈ heap_options 0 4 5 (op_4230_prop_8_4_not_partial_budgetary_nh 1) := by
  change (0 : Multiset ℕ+) ∈ heap_options 0 4 5 (2 : ℕ+)
  simp [heap_options]

lemma op_4230_prop_8_4_not_partial_budgetary_heap_options_left_3 :
    ({(1 : ℕ+), 1} : Multiset ℕ+) ∈ heap_options 0 4 5 (op_4230_prop_8_4_not_partial_budgetary_nh 2) := by
  change ({(1 : ℕ+), 1} : Multiset ℕ+) ∈ heap_options 0 4 5 (3 : ℕ+)
  simp only [heap_options, Set.mem_ofPred_eq]
  norm_num
  exact ⟨1, 1, by norm_num, rfl⟩

lemma op_4230_prop_8_4_not_partial_budgetary_heap_options_left_4 :
    ({(1 : ℕ+), 1} : Multiset ℕ+) ∈ heap_options 0 4 5 (op_4230_prop_8_4_not_partial_budgetary_nh 3) := by
  change ({(1 : ℕ+), 1} : Multiset ℕ+) ∈ heap_options 0 4 5 (4 : ℕ+)
  simp only [heap_options, Set.mem_ofPred_eq]
  norm_num
  right
  exact ⟨1, 1, by norm_num, rfl⟩

lemma op_4230_prop_8_4_not_partial_budgetary_heap_options_left_5 :
    ({(2 : ℕ+), 2} : Multiset ℕ+) ∈ heap_options 0 4 5 (op_4230_prop_8_4_not_partial_budgetary_nh 4) := by
  change ({(2 : ℕ+), 2} : Multiset ℕ+) ∈ heap_options 0 4 5 (5 : ℕ+)
  simp only [heap_options, Set.mem_ofPred_eq]
  norm_num
  left
  exact ⟨2, 2, by norm_num, rfl⟩

lemma op_4230_prop_8_4_not_partial_budgetary_heap_options_left_step (m : ℕ) (hm : 5 ≤ m) :
    ({(1 : ℕ+), op_4230_prop_8_4_not_partial_budgetary_nh (m - 2)} : Multiset ℕ+) ∈
      heap_options 0 4 5 (op_4230_prop_8_4_not_partial_budgetary_nh m) := by
  simp only [heap_options, Set.mem_ofPred_eq]
  norm_num
  left
  refine ⟨?_, 1, op_4230_prop_8_4_not_partial_budgetary_nh (m - 2), ?_, rfl⟩
  · change 3 ≤ m + 1; omega
  · change 1 + ((m - 2) + 1) + 1 = m + 1; omega

lemma op_4230_prop_8_4_not_partial_budgetary_left_wins_rep_single : ∀ (m : ℕ), 1 ≤ m → ∀ r : ℕ,
    LeftWinsFirst game_045_022
      (Multiset.replicate r (1 : ℕ+) + {op_4230_prop_8_4_not_partial_budgetary_nh m}) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm r
    match m, hm with
    | 1, _ =>
      have hR := op_4230_prop_8_4_not_partial_budgetary_heap_options_left_2
      have hstep0 := op_4230_prop_8_4_not_partial_budgetary_test_step 0 4 5 r
        (op_4230_prop_8_4_not_partial_budgetary_nh 1) 0 hR
      have hstep : game_step 0 4 5
          (Multiset.replicate r (1 : ℕ+) + {op_4230_prop_8_4_not_partial_budgetary_nh 1})
          (Multiset.replicate r (1 : ℕ+)) := by
        simpa using hstep0
      refine LeftWinsFirst.step (G := game_045_022) _ _ hstep ?_
      intro M'' hr
      exact absurd hr
        (op_4230_prop_8_4_not_partial_budgetary_no_right_step_ones r M'')
    | 2, _ =>
      have hR := op_4230_prop_8_4_not_partial_budgetary_heap_options_left_3
      have hstep0 := op_4230_prop_8_4_not_partial_budgetary_test_step 0 4 5 r
        (op_4230_prop_8_4_not_partial_budgetary_nh 2) {(1 : ℕ+), 1} hR
      have hstep : game_step 0 4 5
          (Multiset.replicate r (1 : ℕ+) + {op_4230_prop_8_4_not_partial_budgetary_nh 2})
          (Multiset.replicate (r + 2) (1 : ℕ+)) := by
        rw [← op_4230_prop_8_4_not_partial_budgetary_rep_add_two_ones r]
        simpa using hstep0
      refine LeftWinsFirst.step (G := game_045_022) _ _ hstep ?_
      intro M'' hr
      exact absurd hr
        (op_4230_prop_8_4_not_partial_budgetary_no_right_step_ones (r + 2) M'')
    | 3, _ =>
      have hR := op_4230_prop_8_4_not_partial_budgetary_heap_options_left_4
      have hstep0 := op_4230_prop_8_4_not_partial_budgetary_test_step 0 4 5 r
        (op_4230_prop_8_4_not_partial_budgetary_nh 3) {(1 : ℕ+), 1} hR
      have hstep : game_step 0 4 5
          (Multiset.replicate r (1 : ℕ+) + {op_4230_prop_8_4_not_partial_budgetary_nh 3})
          (Multiset.replicate (r + 2) (1 : ℕ+)) := by
        rw [← op_4230_prop_8_4_not_partial_budgetary_rep_add_two_ones r]
        simpa using hstep0
      refine LeftWinsFirst.step (G := game_045_022) _ _ hstep ?_
      intro M'' hr
      exact absurd hr
        (op_4230_prop_8_4_not_partial_budgetary_no_right_step_ones (r + 2) M'')
    | 4, _ =>
      have hR := op_4230_prop_8_4_not_partial_budgetary_heap_options_left_5
      have hstep := op_4230_prop_8_4_not_partial_budgetary_test_step 0 4 5 r
        (op_4230_prop_8_4_not_partial_budgetary_nh 4) {(2 : ℕ+), 2} hR
      refine LeftWinsFirst.step (G := game_045_022) _ _ hstep ?_
      intro M'' hr
      have hM := op_4230_prop_8_4_not_partial_budgetary_right_step_rep_two_two r M'' hr
      rw [hM]
      exact ih 1 (by omega) (by omega) (r + 1)
    | m + 5, _ =>
      have hR := op_4230_prop_8_4_not_partial_budgetary_heap_options_left_step (m + 5) (by omega)
      have hstep0 := op_4230_prop_8_4_not_partial_budgetary_test_step 0 4 5 r
        (op_4230_prop_8_4_not_partial_budgetary_nh (m + 5))
        {(1 : ℕ+), op_4230_prop_8_4_not_partial_budgetary_nh (m + 5 - 2)} hR
      have hstep : game_step 0 4 5
          (Multiset.replicate r (1 : ℕ+) + {op_4230_prop_8_4_not_partial_budgetary_nh (m + 5)})
          (Multiset.replicate (r + 1) (1 : ℕ+) +
            {op_4230_prop_8_4_not_partial_budgetary_nh (m + 5 - 2)}) := by
        rw [← op_4230_prop_8_4_not_partial_budgetary_rep_add_one_single r
          (op_4230_prop_8_4_not_partial_budgetary_nh (m + 5 - 2))]
        simpa using hstep0
      refine LeftWinsFirst.step (G := game_045_022) _ _ hstep ?_
      intro M'' hr
      obtain ⟨h', hplus, hM⟩ :=
        op_4230_prop_8_4_not_partial_budgetary_right_step_rep_single hr
      rw [hM]
      rcases hplus with hp | hp
      · have h'eq : h' = op_4230_prop_8_4_not_partial_budgetary_nh (m + 5 - 3) := by
          apply PNat.coe_inj.mp
          change (h' : ℕ) = (m + 5 - 3) + 1
          change (h' : ℕ) + 1 = ((m + 5 - 2) + 1) at hp
          omega
        rw [h'eq]
        exact ih (m + 5 - 3) (by omega) (by omega) (r + 1)
      · have h'eq : h' = op_4230_prop_8_4_not_partial_budgetary_nh (m + 5 - 4) := by
          apply PNat.coe_inj.mp
          change (h' : ℕ) = (m + 5 - 4) + 1
          change (h' : ℕ) + 2 = ((m + 5 - 2) + 1) at hp
          omega
        rw [h'eq]
        exact ih (m + 5 - 4) (by omega) (by omega) (r + 1)

lemma op_4230_prop_8_4_not_partial_budgetary_not_right_wins_first_one :
    ¬ RightWinsFirst game_045_022 {(1 : ℕ+)} := by
  intro h
  rcases h with ⟨M, M', hstep, _⟩
  exact op_4230_prop_8_4_not_partial_budgetary_no_right_step_ones 1 M'
    (by simpa [game_045_022] using hstep)

lemma op_4230_prop_8_4_not_partial_budgetary_left_wins_single_of_two_le
    (b : ℕ+) (hb : 2 ≤ (b : ℕ)) :
    LeftWinsFirst game_045_022 {b} := by
  let m : ℕ := (b : ℕ) - 1
  have hm : 1 ≤ m := by omega
  have hnh : op_4230_prop_8_4_not_partial_budgetary_nh m = b := by
    apply PNat.coe_inj.mp
    change m + 1 = (b : ℕ)
    simp [m]
    omega
  have hLW := op_4230_prop_8_4_not_partial_budgetary_left_wins_rep_single m hm 0
  rw [hnh] at hLW
  simpa using hLW

/-- Game 0.45:0.22 is not partial budgetary. -/
theorem op_4230_prop_8_4_not_partial_budgetary :
    ¬ IsPartialBudgetary game_045_022 := by
  intro hbudget
  unfold IsPartialBudgetary at hbudget
  rcases hbudget with ⟨a, b, hab, f, hfa, hfb, hcond⟩
  have hsupp_b : ∀ h ∈ ({b} : Multiset ℕ+), h = a ∨ h = b := by
    intro h hh
    simp only [Multiset.mem_singleton] at hh
    exact Or.inr hh
  have hweight_b : (Multiset.map f ({b} : Multiset ℕ+)).sum < 0 := by
    simpa using hfb
  have hbad := (hcond {b} hsupp_b).2.1 hweight_b
  rcases hbad with ⟨hnotL, hR⟩
  by_cases hb1 : b = 1
  · subst b
    exact op_4230_prop_8_4_not_partial_budgetary_not_right_wins_first_one hR
  · have hb2 : 2 ≤ (b : ℕ) := by
      have hpos : 1 ≤ (b : ℕ) := b.pos
      have hne : (b : ℕ) ≠ 1 := by
        intro hv
        apply hb1
        apply PNat.coe_inj.mp
        simpa using hv
      omega
    exact hnotL (op_4230_prop_8_4_not_partial_budgetary_left_wins_single_of_two_le b hb2)
