import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NatSubtractionGameFamily
import AFTD.Kb.GameTheoryEconomics.NatSubtractionDefect
import AFTD.Kb.GameTheoryEconomics.Op3065SporadicExtremizerPeriodSeven
import AFTD.Kb.GameTheoryEconomics.NatSubtractionDiff
import AFTD.Kb.GameTheoryEconomics.NatSubtractionPPositions

/-!
# op_3065_sporadic_extremizer_period_thirteen

Topic: combinatorial_games   Node: 972ebf270c2d

Provenance: helper lemma. arXiv:2612.03786

At period p = 13, the residue set R = {0, 1, 4, 5, 9} contains 0, is a subset of {0, ..., 12}, differs from the initial interval Finset.range ((13 - 1) / 3 + 1) = {0, 1, 2, 3, 4}, and admits a least move set S for W = {n : ℕ | n % 13 ∈ R} whose defect set nat_subtraction_defect W S has cardinality at least (13 - 2) / 3 = 3.
-/

lemma op_3065_sporadic_extremizer_period_thirteen_p_pos (x : ℕ) :
    nat_subtraction_p_positions {2, 6, 7} x ↔
      x % 13 = 0 ∨ x % 13 = 1 ∨ x % 13 = 4 ∨ x % 13 = 5 ∨ x % 13 = 9 := by
  induction' x using Nat.strong_induction_on with x ih
  rw [op_3065_sporadic_extremizer_period_seven_rec]
  have h2 : (2 ≤ x → ¬nat_subtraction_p_positions {2, 6, 7} (x - 2)) ↔
            (2 ≤ x → ¬((x - 2) % 13 = 0 ∨ (x - 2) % 13 = 1 ∨ (x - 2) % 13 = 4 ∨ (x - 2) % 13 = 5 ∨ (x - 2) % 13 = 9)) := by
    by_cases hx : 2 ≤ x
    · simp only [hx, true_implies]
      rw [ih (x - 2) (by omega)]
    · simp [hx]
  have h6 : (6 ≤ x → ¬nat_subtraction_p_positions {2, 6, 7} (x - 6)) ↔
            (6 ≤ x → ¬((x - 6) % 13 = 0 ∨ (x - 6) % 13 = 1 ∨ (x - 6) % 13 = 4 ∨ (x - 6) % 13 = 5 ∨ (x - 6) % 13 = 9)) := by
    by_cases hx : 6 ≤ x
    · simp only [hx, true_implies]
      rw [ih (x - 6) (by omega)]
    · simp [hx]
  have h7 : (7 ≤ x → ¬nat_subtraction_p_positions {2, 6, 7} (x - 7)) ↔
            (7 ≤ x → ¬((x - 7) % 13 = 0 ∨ (x - 7) % 13 = 1 ∨ (x - 7) % 13 = 4 ∨ (x - 7) % 13 = 5 ∨ (x - 7) % 13 = 9)) := by
    by_cases hx : 7 ≤ x
    · simp only [hx, true_implies]
      rw [ih (x - 7) (by omega)]
    · simp [hx]
  constructor
  · intro h
    have s2 : 2 ≤ x → ¬nat_subtraction_p_positions {2, 6, 7} (x - 2) :=
      fun hx => h 2 (by simp) (by norm_num) hx
    have s6 : 6 ≤ x → ¬nat_subtraction_p_positions {2, 6, 7} (x - 6) :=
      fun hx => h 6 (by simp) (by norm_num) hx
    have s7 : 7 ≤ x → ¬nat_subtraction_p_positions {2, 6, 7} (x - 7) :=
      fun hx => h 7 (by simp) (by norm_num) hx
    have w2 := h2.mp s2
    have w6 := h6.mp s6
    have w7 := h7.mp s7
    omega
  · intro h s hs hs0 hle
    rcases hs with (rfl | rfl | rfl)
    · rw [ih (x - 2) (by omega)]
      omega
    · rw [ih (x - 6) (by omega)]
      omega
    · rw [ih (x - 7) (by omega)]
      omega

lemma op_3065_sporadic_extremizer_period_thirteen_not_mem_T_of_diff (T : Set ℕ)
    (hTW : ∀ x, nat_subtraction_p_positions T x ↔ x % 13 ∈ ({0, 1, 4, 5, 9} : Finset ℕ))
    {s : ℕ} (hs0 : s ≠ 0) (u v : ℕ)
    (hu : u % 13 ∈ ({0, 1, 4, 5, 9} : Finset ℕ))
    (hv : v % 13 ∈ ({0, 1, 4, 5, 9} : Finset ℕ))
    (h : u = v + s) : s ∉ T := by
  intro hs
  have huP : nat_subtraction_p_positions T u := (hTW u).mpr hu
  have hvP : nat_subtraction_p_positions T v := (hTW v).mpr hv
  rw [op_3065_sporadic_extremizer_period_seven_rec] at huP
  have hsle : s ≤ u := by omega
  have := huP s hs hs0 hsle
  have heq : u - s = v := by omega
  rw [heq] at this
  exact this hvP

lemma op_3065_sporadic_extremizer_period_thirteen_is_least :
    IsLeast (nat_subtraction_game_family {n | n % 13 ∈ ({0, 1, 4, 5, 9} : Finset ℕ)})
      ({2, 6, 7} : Set ℕ) := by
  refine ⟨⟨by decide, fun x => by rw [op_3065_sporadic_extremizer_period_thirteen_p_pos x]; simp [Finset.mem_insert, Finset.mem_singleton]⟩, ?_⟩
  rintro T ⟨hT0, hTW⟩
  have hTW' : ∀ x, nat_subtraction_p_positions T x ↔ x % 13 ∈ ({0, 1, 4, 5, 9} : Finset ℕ) := hTW
  intro s hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  have h1 : 1 ∉ T := op_3065_sporadic_extremizer_period_thirteen_not_mem_T_of_diff T hTW' (by norm_num) 1 0 (by decide) (by decide) (by norm_num)
  have h3 : 3 ∉ T := op_3065_sporadic_extremizer_period_thirteen_not_mem_T_of_diff T hTW' (by norm_num) 4 1 (by decide) (by decide) (by norm_num)
  have h4 : 4 ∉ T := op_3065_sporadic_extremizer_period_thirteen_not_mem_T_of_diff T hTW' (by norm_num) 4 0 (by decide) (by decide) (by norm_num)
  have h5 : 5 ∉ T := op_3065_sporadic_extremizer_period_thirteen_not_mem_T_of_diff T hTW' (by norm_num) 5 0 (by decide) (by decide) (by norm_num)
  have h8 : 8 ∉ T := op_3065_sporadic_extremizer_period_thirteen_not_mem_T_of_diff T hTW' (by norm_num) 9 1 (by decide) (by decide) (by norm_num)
  have h9 : 9 ∉ T := op_3065_sporadic_extremizer_period_thirteen_not_mem_T_of_diff T hTW' (by norm_num) 9 0 (by decide) (by decide) (by norm_num)
  have h10 : 10 ∉ T := op_3065_sporadic_extremizer_period_thirteen_not_mem_T_of_diff T hTW' (by norm_num) 14 4 (by decide) (by decide) (by norm_num)
  have h2N : ¬nat_subtraction_p_positions T 2 := by
    intro h; have := (hTW' 2).mp h; revert this; decide
  have h3N : ¬nat_subtraction_p_positions T 3 := by
    intro h; have := (hTW' 3).mp h; revert this; decide
  have h6N : ¬nat_subtraction_p_positions T 6 := by
    intro h; have := (hTW' 6).mp h; revert this; decide
  have h8N : ¬nat_subtraction_p_positions T 8 := by
    intro h; have := (hTW' 8).mp h; revert this; decide
  have h10N : ¬nat_subtraction_p_positions T 10 := by
    intro h; have := (hTW' 10).mp h; revert this; decide
  have h2T : 2 ∈ T := by
    have h := h2N
    rw [op_3065_sporadic_extremizer_period_seven_rec] at h
    push Not at h
    obtain ⟨t, ht, ht0, htle, htP⟩ := h
    have : 1 ≤ t := Nat.pos_of_ne_zero ht0
    interval_cases t
    · exact absurd ht h1
    · exact ht
  have h7T : 7 ∈ T := by
    have h := h8N
    rw [op_3065_sporadic_extremizer_period_seven_rec] at h
    push Not at h
    obtain ⟨t, ht, ht0, htle, htP⟩ := h
    have : 1 ≤ t := Nat.pos_of_ne_zero ht0
    interval_cases t
    · exact absurd ht h1
    · have : 8 - 2 = 6 := by rfl
      rw [this] at htP; exact absurd htP h6N
    · exact absurd ht h3
    · exact absurd ht h4
    · exact absurd ht h5
    · have : 8 - 6 = 2 := by rfl
      rw [this] at htP; exact absurd htP h2N
    · exact ht
    · exact absurd ht h8
  have h6T : 6 ∈ T := by
    have h := h10N
    rw [op_3065_sporadic_extremizer_period_seven_rec] at h
    push Not at h
    obtain ⟨t, ht, ht0, htle, htP⟩ := h
    have : 1 ≤ t := Nat.pos_of_ne_zero ht0
    interval_cases t
    · exact absurd ht h1
    · have : 10 - 2 = 8 := by rfl
      rw [this] at htP; exact absurd htP h8N
    · exact absurd ht h3
    · exact absurd ht h4
    · exact absurd ht h5
    · exact ht
    · have : 10 - 7 = 3 := by rfl
      rw [this] at htP; exact absurd htP h3N
    · exact absurd ht h8
    · exact absurd ht h9
    · exact absurd ht h10
  rcases hs with (rfl | rfl | rfl)
  · exact h2T
  · exact h6T
  · exact h7T

lemma op_3065_sporadic_extremizer_period_thirteen_2_not_diff :
    2 ∉ nat_subtraction_diff {n : ℕ | n % 13 ∈ ({0, 1, 4, 5, 9} : Finset ℕ)}
                             {n : ℕ | n % 13 ∈ ({0, 1, 4, 5, 9} : Finset ℕ)} := by
  intro ⟨u, hu, v, hv, huv⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with (hu | hu | hu | hu | hu) <;>
  rcases hv with (hv | hv | hv | hv | hv) <;>
  omega

lemma op_3065_sporadic_extremizer_period_thirteen_6_not_diff :
    6 ∉ nat_subtraction_diff {n : ℕ | n % 13 ∈ ({0, 1, 4, 5, 9} : Finset ℕ)}
                             {n : ℕ | n % 13 ∈ ({0, 1, 4, 5, 9} : Finset ℕ)} := by
  intro ⟨u, hu, v, hv, huv⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  have : v % 13 < 13 := Nat.mod_lt v (by norm_num)
  rcases hu with (hu | hu | hu | hu | hu) <;>
  rcases hv with (hv | hv | hv | hv | hv) <;>
  omega

lemma op_3065_sporadic_extremizer_period_thirteen_defect_card :
    3 ≤ Set.ncard (nat_subtraction_defect {n : ℕ | n % 13 ∈ ({0, 1, 4, 5, 9} : Finset ℕ)}
                                          ({2, 6, 7} : Set ℕ)) := by
  have hfin : (nat_subtraction_defect {n : ℕ | n % 13 ∈ ({0, 1, 4, 5, 9} : Finset ℕ)}
                                      ({2, 6, 7} : Set ℕ)).Finite := by
    have hsub : nat_subtraction_defect {n : ℕ | n % 13 ∈ ({0, 1, 4, 5, 9} : Finset ℕ)}
                                       ({2, 6, 7} : Set ℕ) ⊆ Set.Iic 7 := by
      intro w hw
      obtain ⟨⟨⟨s, hs, m, hm, hsm⟩, hwW⟩, hw0⟩ := hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      simp only [Set.mem_Iic]
      rcases hs with (rfl | rfl | rfl) <;> omega
    exact (Set.finite_Iic 7).subset hsub
  have h1 : 1 ∈ nat_subtraction_defect {n : ℕ | n % 13 ∈ ({0, 1, 4, 5, 9} : Finset ℕ)}
                                       ({2, 6, 7} : Set ℕ) := by
    refine ⟨⟨⟨7, by simp, 6, op_3065_sporadic_extremizer_period_thirteen_6_not_diff, rfl⟩, by decide⟩, by norm_num⟩
  have h4 : 4 ∈ nat_subtraction_defect {n : ℕ | n % 13 ∈ ({0, 1, 4, 5, 9} : Finset ℕ)}
                                       ({2, 6, 7} : Set ℕ) := by
    refine ⟨⟨⟨6, by simp, 2, op_3065_sporadic_extremizer_period_thirteen_2_not_diff, rfl⟩, by decide⟩, by norm_num⟩
  have h5 : 5 ∈ nat_subtraction_defect {n : ℕ | n % 13 ∈ ({0, 1, 4, 5, 9} : Finset ℕ)}
                                       ({2, 6, 7} : Set ℕ) := by
    refine ⟨⟨⟨7, by simp, 2, op_3065_sporadic_extremizer_period_thirteen_2_not_diff, rfl⟩, by decide⟩, by norm_num⟩
  have hsub : ({1, 4, 5} : Set ℕ) ⊆ nat_subtraction_defect {n : ℕ | n % 13 ∈ ({0, 1, 4, 5, 9} : Finset ℕ)}
                                                           ({2, 6, 7} : Set ℕ) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with (rfl | rfl | rfl)
    · exact h1
    · exact h4
    · exact h5
  have hcard : Set.ncard ({1, 4, 5} : Set ℕ) = 3 := by
    have : ({1, 4, 5} : Finset ℕ).card = 3 := by decide
    have hcoe : ({1, 4, 5} : Set ℕ) = (({1, 4, 5} : Finset ℕ) : Set ℕ) := by simp
    rw [hcoe, Set.ncard_coe_finset, this]
  rw [← hcard]
  exact Set.ncard_le_ncard hsub hfin

/-- Sporadic non-interval extremizer R = {0, 1, 4, 5, 9} at period p = 13 with defect at least 3. -/
theorem op_3065_sporadic_extremizer_period_thirteen :
    let p : ℕ := 13
    let R : Finset ℕ := {0, 1, 4, 5, 9}
    let W : Set ℕ := {n | n % p ∈ R}
    0 ∈ R ∧ (∀ r ∈ R, r < p) ∧ R ≠ Finset.range ((p - 1) / 3 + 1) ∧
      ∃ (S : Set ℕ), IsLeast (nat_subtraction_game_family W) S ∧
        (p - 2) / 3 ≤ Set.ncard (nat_subtraction_defect W S) := by
  dsimp only
  refine ⟨by simp, ?_, by decide, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl) <;> omega
  · refine ⟨({2, 6, 7} : Set ℕ),
      op_3065_sporadic_extremizer_period_thirteen_is_least, ?_⟩
    simpa using op_3065_sporadic_extremizer_period_thirteen_defect_card
