import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NatSubtractionGameFamily
import AFTD.Kb.GameTheoryEconomics.NatSubtractionDefect
import AFTD.Kb.GameTheoryEconomics.NatSubtractionDiff
import AFTD.Kb.GameTheoryEconomics.NatSubtractionPPositions

/-!
# op_3065_sporadic_extremizer_period_seven

Topic: combinatorial_games   Node: 356a45ed4c35

Provenance: helper lemma. arXiv:2612.03786

At period p = 7, the residue set R = {0, 2} contains 0, is a subset of {0, ..., 6}, differs from the initial interval Finset.range ((7 - 1) / 3 + 1) = {0, 1, 2}, and admits a least move set S for W = {n : ℕ | n % 7 ∈ R} whose defect set nat_subtraction_defect W S has cardinality at least (7 - 2) / 3 = 1.
-/

lemma op_3065_sporadic_extremizer_period_seven_rec (S : Set ℕ) (x : ℕ) :
    nat_subtraction_p_positions S x ↔
      ∀ s ∈ S, s ≠ 0 → s ≤ x → ¬ nat_subtraction_p_positions S (x - s) := by
  rw [nat_subtraction_p_positions]
  constructor
  · intro h s hs h0 hle hfound
    have hx : x = (x - s) + s := by omega
    exact h s hs h0 (x - s) hx hfound
  · intro h s hs h0 y hy
    have hys : y = x - s := by omega
    have hle : s ≤ x := by omega
    have := h s hs h0 hle
    simpa [hys] using this

lemma op_3065_sporadic_extremizer_period_seven_step (x : ℕ) :
    nat_subtraction_p_positions ({1, 3, 4} : Set ℕ) x ↔
      (1 ≤ x → ¬ nat_subtraction_p_positions ({1, 3, 4} : Set ℕ) (x - 1)) ∧
      (3 ≤ x → ¬ nat_subtraction_p_positions ({1, 3, 4} : Set ℕ) (x - 3)) ∧
      (4 ≤ x → ¬ nat_subtraction_p_positions ({1, 3, 4} : Set ℕ) (x - 4)) := by
  rw [op_3065_sporadic_extremizer_period_seven_rec]
  constructor
  · intro h
    exact ⟨fun hx => h 1 (by simp) (by norm_num) hx,
      fun hx => h 3 (by simp) (by norm_num) hx,
      fun hx => h 4 (by simp) (by norm_num) hx⟩
  · intro h s hs h0 hle
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · exact h.1 hle
    · exact h.2.1 hle
    · exact h.2.2 hle

lemma op_3065_sporadic_extremizer_period_seven_p_positions (x : ℕ) :
    nat_subtraction_p_positions ({1, 3, 4} : Set ℕ) x ↔
      x % 7 = 0 ∨ x % 7 = 2 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
      rw [op_3065_sporadic_extremizer_period_seven_step]
      have e1 :
          (1 ≤ x → ¬ nat_subtraction_p_positions ({1, 3, 4} : Set ℕ) (x - 1)) ↔
          (1 ≤ x → ¬ ((x - 1) % 7 = 0 ∨ (x - 1) % 7 = 2)) := by
        by_cases hx : 1 ≤ x
        · simp [hx, ih (x - 1) (by omega)]
        · simp [hx]
      have e3 :
          (3 ≤ x → ¬ nat_subtraction_p_positions ({1, 3, 4} : Set ℕ) (x - 3)) ↔
          (3 ≤ x → ¬ ((x - 3) % 7 = 0 ∨ (x - 3) % 7 = 2)) := by
        by_cases hx : 3 ≤ x
        · simp [hx, ih (x - 3) (by omega)]
        · simp [hx]
      have e4 :
          (4 ≤ x → ¬ nat_subtraction_p_positions ({1, 3, 4} : Set ℕ) (x - 4)) ↔
          (4 ≤ x → ¬ ((x - 4) % 7 = 0 ∨ (x - 4) % 7 = 2)) := by
        by_cases hx : 4 ≤ x
        · simp [hx, ih (x - 4) (by omega)]
        · simp [hx]
      rw [e1, e3, e4]
      omega

lemma op_3065_sporadic_extremizer_period_seven_is_least :
    IsLeast
      (nat_subtraction_game_family
        {n : ℕ | n % 7 ∈ ({0, 2} : Finset ℕ)})
      ({1, 3, 4} : Set ℕ) := by
  let W : Set ℕ := {n : ℕ | n % 7 ∈ ({0, 2} : Finset ℕ)}
  constructor
  · rw [nat_subtraction_game_family]
    constructor
    · simp
    · intro x
      rw [op_3065_sporadic_extremizer_period_seven_p_positions x]
      simp
  · intro T hT
    rw [nat_subtraction_game_family] at hT
    rcases hT with ⟨hT0, hTP⟩
    have hP0 : nat_subtraction_p_positions T 0 := by
      apply hTP 0 |>.mpr
      simp
    have hP2 : nat_subtraction_p_positions T 2 := by
      apply hTP 2 |>.mpr
      simp
    have hP7 : nat_subtraction_p_positions T 7 := by
      apply hTP 7 |>.mpr
      simp
    have hnP1 : ¬ nat_subtraction_p_positions T 1 := by
      intro h
      have : (1 : ℕ) ∈ W := (hTP 1).mp h
      simp [W] at this
    have hnP3 : ¬ nat_subtraction_p_positions T 3 := by
      intro h
      have : (3 : ℕ) ∈ W := (hTP 3).mp h
      simp [W] at this
    have hnP4 : ¬ nat_subtraction_p_positions T 4 := by
      intro h
      have : (4 : ℕ) ∈ W := (hTP 4).mp h
      simp [W] at this
    have hnP5 : ¬ nat_subtraction_p_positions T 5 := by
      intro h
      have : (5 : ℕ) ∈ W := (hTP 5).mp h
      simp [W] at this
    have h1T : (1 : ℕ) ∈ T := by
      by_contra h1
      have hP1 : nat_subtraction_p_positions T 1 := by
        rw [op_3065_sporadic_extremizer_period_seven_rec]
        intro s hs h0 hle
        have hs1 : s = 1 := by omega
        subst s
        exact absurd hs h1
      exact hnP1 hP1
    have h2not : (2 : ℕ) ∉ T := by
      intro h2
      have hbad : ¬ nat_subtraction_p_positions T (2 - 2) :=
        (op_3065_sporadic_extremizer_period_seven_rec T 2).mp hP2 2 h2 (by norm_num) (by omega)
      exact hbad hP0
    have h5not : (5 : ℕ) ∉ T := by
      intro h5
      have hbad : ¬ nat_subtraction_p_positions T (7 - 5) :=
        (op_3065_sporadic_extremizer_period_seven_rec T 7).mp hP7 5 h5 (by norm_num) (by omega)
      exact hbad hP2
    have h4T : (4 : ℕ) ∈ T := by
      by_contra h4
      have hP4 : nat_subtraction_p_positions T 4 := by
        rw [op_3065_sporadic_extremizer_period_seven_rec]
        intro s hs h0 hle
        interval_cases s
        · exact absurd rfl h0
        · simpa using hnP3
        · exact absurd hs h2not
        · simpa using hnP1
        · exact absurd hs h4
      exact hnP4 hP4
    have h3T : (3 : ℕ) ∈ T := by
      by_contra h3
      have hP5 : nat_subtraction_p_positions T 5 := by
        rw [op_3065_sporadic_extremizer_period_seven_rec]
        intro s hs h0 hle
        interval_cases s
        · exact absurd rfl h0
        · simpa using hnP4
        · exact absurd hs h2not
        · exact absurd hs h3
        · simpa using hnP1
        · exact absurd hs h5not
      exact hnP5 hP5
    intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · exact h1T
    · exact h3T
    · exact h4T

lemma op_3065_sporadic_extremizer_period_seven_defect_card :
    (1 : ℕ) ≤ Set.ncard (nat_subtraction_defect
      {n : ℕ | n % 7 ∈ ({0, 2} : Finset ℕ)}
      ({1, 3, 4} : Set ℕ)) := by
  let W : Set ℕ := {n : ℕ | n % 7 ∈ ({0, 2} : Finset ℕ)}
  let S : Set ℕ := {1, 3, 4}
  have h1notdiff : (1 : ℕ) ∉ nat_subtraction_diff W W := by
    rw [nat_subtraction_diff]
    intro h
    rcases h with ⟨u, hu, v, hv, huv⟩
    have hu' : u % 7 = 0 ∨ u % 7 = 2 := by simpa [W] using hu
    have hv' : v % 7 = 0 ∨ v % 7 = 2 := by simpa [W] using hv
    omega
  have h2mem : (2 : ℕ) ∈ nat_subtraction_defect W S := by
    rw [nat_subtraction_defect]
    refine ⟨?_, by norm_num⟩
    rw [Set.mem_inter_iff]
    constructor
    · rw [nat_subtraction_diff]
      refine ⟨3, ?_, 1, h1notdiff, ?_⟩
      · simp [S]
      · norm_num
    · simp [W]
  have hsubset : ∀ w ∈ nat_subtraction_defect W S, w = 2 := by
    intro w hw
    rw [nat_subtraction_defect] at hw
    rcases hw with ⟨hwAW, hwpos⟩
    rw [Set.mem_inter_iff] at hwAW
    rcases hwAW with ⟨hwA, hwW⟩
    rw [nat_subtraction_diff] at hwA
    rcases hwA with ⟨s, hs, m, hm, hsm⟩
    simp [S] at hs
    have hwle : w ≤ 4 := by omega
    have hw' : w % 7 = 0 ∨ w % 7 = 2 := by simpa [W] using hwW
    interval_cases w <;> simp_all
  have hdefeq : nat_subtraction_defect W S = {2} := by
    ext w
    constructor
    · intro hw
      exact Set.mem_singleton_iff.mpr (hsubset w hw)
    · intro hw
      rw [Set.mem_singleton_iff] at hw
      subst w
      exact h2mem
  have hcard : Set.ncard (nat_subtraction_defect W S) = 1 := by
    rw [hdefeq, Set.ncard_singleton]
  rw [hcard]

/-- Sporadic non-interval extremizer R = {0, 2} at period p = 7 with defect at least 1. -/
theorem op_3065_sporadic_extremizer_period_seven :
    let p : ℕ := 7
    let R : Finset ℕ := {0, 2}
    let W : Set ℕ := {n | n % p ∈ R}
    0 ∈ R ∧ (∀ r ∈ R, r < p) ∧ R ≠ Finset.range ((p - 1) / 3 + 1) ∧
      ∃ (S : Set ℕ), IsLeast (nat_subtraction_game_family W) S ∧
        (p - 2) / 3 ≤ Set.ncard (nat_subtraction_defect W S) := by
  dsimp only
  refine ⟨by simp, ?_, by decide, ?_⟩
  · intro r hr
    simp at hr
    omega
  · refine ⟨({1, 3, 4} : Set ℕ),
      op_3065_sporadic_extremizer_period_seven_is_least, ?_⟩
    simpa using op_3065_sporadic_extremizer_period_seven_defect_card
