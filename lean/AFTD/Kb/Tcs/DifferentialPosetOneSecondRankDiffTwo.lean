import AFTD.Prelude
import AFTD.Kb.Tcs.DifferentialPoset
import AFTD.Kb.Tcs.DifferentialRankSize

/-!
# differential_poset_one_second_rank_diff_two

Topic: combinatorics   Node: 0f9d8580531f

Provenance: formalization of a published result. Source: arXiv:2612.38670, after Thm 1.1; Stanley 1988, Section 2

For any 1-differential poset, the second rank difference at rank 2 is non-negative: p_2 - 2 * p_1 + p_0 ≥ 0.
-/

lemma differential_poset_one_second_rank_diff_two_not_covby_bot
    (α : Type*) [PartialOrder α] [OrderBot α] (w : α) : ¬ (w ⋖ ⊥) := by
  intro h
  exact lt_irrefl ⊥ (lt_of_le_of_lt bot_le h.1)

lemma differential_poset_one_second_rank_diff_two_card_covby_bot
    (α : Type*) [PartialOrder α] [OrderBot α] :
    Nat.card {w : α // w ⋖ (⊥ : α)} = 0 := by
  have : IsEmpty {w : α // w ⋖ (⊥ : α)} :=
    ⟨fun ⟨w, hw⟩ => differential_poset_one_second_rank_diff_two_not_covby_bot α w hw⟩
  exact Nat.card_eq_zero.mpr (Or.inl this)

lemma differential_poset_one_second_rank_diff_two_grade_zero_iff
    (α : Type*) [PartialOrder α] [OrderBot α] [GradeMinOrder ℕ α] (x : α) :
    grade ℕ x = 0 ↔ x = ⊥ := by
  constructor
  · intro hx
    by_contra h
    have hlt : ⊥ < x := lt_of_le_of_ne bot_le (Ne.symm h)
    have hlt' := grade_strictMono (α := α) (𝕆 := ℕ) hlt
    rw [grade_bot (α := α) (𝕆 := ℕ), hx] at hlt'
    exact Nat.not_lt_zero 0 hlt'
  · rintro rfl
    exact grade_bot

lemma differential_poset_one_second_rank_diff_two_rank_zero_size
    (α : Type*) [PartialOrder α] [OrderBot α] [GradeMinOrder ℕ α] :
    differentialRankSize α 0 = 1 := by
  dsimp [differentialRankSize]
  have h_set : {x : α // grade ℕ x = 0} ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => ⟨⊥, grade_bot⟩
    left_inv := fun ⟨x, hx⟩ => by
      have : x = ⊥ := (differential_poset_one_second_rank_diff_two_grade_zero_iff α x).mp hx
      subst this
      rfl
    right_inv := fun () => rfl
  }
  rw [Nat.card_congr h_set]
  simp

lemma differential_poset_one_second_rank_diff_two_rank_one_eq_covby_bot
    (α : Type*) [PartialOrder α] [OrderBot α] [GradeMinOrder ℕ α] (x : α) :
    grade ℕ x = 1 ↔ ⊥ ⋖ x := by
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · rw [bot_lt_iff_ne_bot]
      rintro rfl
      have := grade_bot (α := α) (𝕆 := ℕ)
      rw [hx] at this
      exact Nat.zero_ne_one this.symm
    · intro y hy1 hy2
      have hg1 := grade_strictMono (α := α) (𝕆 := ℕ) hy1
      have hg2 := grade_strictMono (α := α) (𝕆 := ℕ) hy2
      have hb : grade ℕ (⊥ : α) = 0 := grade_bot
      rw [hb] at hg1
      rw [hx] at hg2
      omega
  · intro h
    have hc := h.grade ℕ
    have hb : grade ℕ (⊥ : α) = 0 := grade_bot
    rw [hb] at hc
    rw [Nat.covBy_iff_add_one_eq] at hc
    exact hc.symm

lemma differential_poset_one_second_rank_diff_two_card_covby_bot_one
    (α : Type*) [PartialOrder α] [OrderBot α] [GradeMinOrder ℕ α] [DifferentialPoset 1 α] :
    Nat.card {z : α // ⊥ ⋖ z} = 1 := by
  have hcov := DifferentialPoset.card_covby (r := 1) (⊥ : α)
  rw [differential_poset_one_second_rank_diff_two_card_covby_bot α] at hcov
  exact hcov

lemma differential_poset_one_second_rank_diff_two_rank_one_size
    (α : Type*) [PartialOrder α] [OrderBot α] [GradeMinOrder ℕ α] [DifferentialPoset 1 α] :
    differentialRankSize α 1 = 1 := by
  dsimp [differentialRankSize]
  have h_equiv : {x : α // grade ℕ x = 1} ≃ {z : α // ⊥ ⋖ z} :=
    Equiv.subtypeEquiv (Equiv.refl α) (fun x => differential_poset_one_second_rank_diff_two_rank_one_eq_covby_bot α x)
  rw [Nat.card_congr h_equiv]
  exact differential_poset_one_second_rank_diff_two_card_covby_bot_one α

lemma differential_poset_one_second_rank_diff_two_exists_unique_rank_one
    (α : Type*) [PartialOrder α] [OrderBot α] [GradeMinOrder ℕ α] [DifferentialPoset 1 α] :
    ∃ y : α, (⊥ ⋖ y) ∧ ∀ z : α, (⊥ ⋖ z) → z = y := by
  have h := differential_poset_one_second_rank_diff_two_card_covby_bot_one α
  rcases Nat.card_eq_one_iff_exists.mp h with ⟨⟨y, hy⟩, hall⟩
  refine ⟨y, hy, ?_⟩
  intro z hz
  have := hall ⟨z, hz⟩
  injection this

lemma differential_poset_one_second_rank_diff_two_covby_y_iff_grade_two
    (α : Type*) [PartialOrder α] [OrderBot α] [GradeMinOrder ℕ α] [DifferentialPoset 1 α]
    (y : α) (hy : ⊥ ⋖ y) (hy_uniq : ∀ z : α, (⊥ ⋖ z) → z = y) (x : α) :
    y ⋖ x ↔ grade ℕ x = 2 := by
  constructor
  · intro h
    have hc := h.grade ℕ
    have hy_grade : grade ℕ y = 1 :=
      (differential_poset_one_second_rank_diff_two_rank_one_eq_covby_bot α y).mpr hy
    rw [hy_grade] at hc
    rw [Nat.covBy_iff_add_one_eq] at hc
    exact hc.symm
  · intro hx
    have hbot_lt_x : ⊥ < x := by
      refine lt_of_le_of_ne bot_le ?_
      rintro rfl
      have hb : grade ℕ (⊥ : α) = 0 := grade_bot
      omega
    have hnot_cov : ¬ (⊥ ⋖ x) := by
      intro hcov
      have hc := hcov.grade ℕ
      have hb : grade ℕ (⊥ : α) = 0 := grade_bot
      rw [hb, hx] at hc
      rw [Nat.covBy_iff_add_one_eq] at hc
      omega
    have hex : ∃ c, ⊥ < c ∧ c < x := by
      by_contra h_none
      apply hnot_cov
      refine ⟨hbot_lt_x, ?_⟩
      intro c hac hcx
      apply h_none
      exact ⟨c, hac, hcx⟩
    rcases hex with ⟨c, hbot_c, hcx⟩
    have hgc1 := grade_strictMono (α := α) (𝕆 := ℕ) hbot_c
    have hgc2 := grade_strictMono (α := α) (𝕆 := ℕ) hcx
    have hb : grade ℕ (⊥ : α) = 0 := grade_bot
    rw [hb] at hgc1
    rw [hx] at hgc2
    have hgrade_c : grade ℕ c = 1 := by omega
    have hcov_c : ⊥ ⋖ c :=
      (differential_poset_one_second_rank_diff_two_rank_one_eq_covby_bot α c).mp hgrade_c
    have hc_eq_y : c = y := hy_uniq c hcov_c
    subst hc_eq_y
    rw [covBy_iff_lt_covBy_grade (𝕆 := ℕ)]
    refine ⟨hcx, ?_⟩
    have hy_grade : grade ℕ c = 1 :=
      (differential_poset_one_second_rank_diff_two_rank_one_eq_covby_bot α c).mpr hcov_c
    rw [hy_grade, hx]
    rw [Nat.covBy_iff_add_one_eq]

/-- The second rank difference of a 1-differential poset at rank 2 is non-negative. -/
theorem differential_poset_one_second_rank_diff_two
    (α : Type*) [PartialOrder α] [OrderBot α] [GradeMinOrder ℕ α]
    [DifferentialPoset 1 α] :
    0 ≤ (differentialRankSize α 2 : ℤ) - 2 * (differentialRankSize α 1 : ℤ) + (differentialRankSize α 0 : ℤ) := by
  rw [differential_poset_one_second_rank_diff_two_rank_zero_size α,
      differential_poset_one_second_rank_diff_two_rank_one_size α]
  rcases differential_poset_one_second_rank_diff_two_exists_unique_rank_one α with ⟨y, hy, hy_uniq⟩
  dsimp [differentialRankSize]
  have h_equiv : {x : α // grade ℕ x = 2} ≃ {z : α // y ⋖ z} :=
    Equiv.subtypeEquiv (Equiv.refl α)
      (fun x => (differential_poset_one_second_rank_diff_two_covby_y_iff_grade_two α y hy hy_uniq x).symm)
  rw [Nat.card_congr h_equiv]
  have hcov := DifferentialPoset.card_covby (r := 1) y
  rw [hcov]
  push_cast
  omega
