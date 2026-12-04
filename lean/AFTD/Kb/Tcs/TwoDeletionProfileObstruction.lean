import AFTD.Prelude

/-!
# two_deletion_profile_obstruction

Topic: combinatorics   Node: 4bd779323729

Provenance: helper lemma. Arithmetic for the seven-list obstruction to a proposed induction toward arXiv:2612.00371, Conjecture 8.2.

For any finite family with deficit four and weight 8/27, if all one-element deletions have deficit four and weight at least 2303/5832, and all two-element deletions have deficit three and weight at least 2765/5832, then no deletion of one or two elements satisfies the deficit-scaled inequality for a base above 5/8.
-/

theorem two_deletion_profile_obstruction {α : Type*} [DecidableEq α]
    (p : ℝ) (hp : (5:ℝ)/8 < p) (w : Finset α → ℝ) (d : Finset α → ℕ)
    (F : Finset α) (hdf : d F = 4) (hwf : w F = (8:ℝ)/27)
    (h1 : ∀ B ⊆ F, B.card = 1 → d (F \ B) = 4 ∧ (2303:ℝ)/5832 ≤ w (F \ B))
    (h2 : ∀ B ⊆ F, B.card = 2 → d (F \ B) = 3 ∧ (2765:ℝ)/5832 ≤ w (F \ B)) :
    ¬ ∃ B : Finset α, B ⊆ F ∧ B.Nonempty ∧ B.card ≤ 2 ∧
      d (F \ B) ≤ d F ∧ p ^ (d F - d (F \ B)) * w (F \ B) ≤ w F := by
  classical
  rintro ⟨B,hBF,hne,hsize,_,hbound⟩
  have hb : 1 ≤ B.card := Finset.one_le_card.mpr hne
  have hcases : B.card = 1 ∨ B.card = 2 := by omega
  rcases hcases with hcard | hcard
  · obtain ⟨hd,hw⟩ := h1 B hBF hcard
    rw [hdf,hd,hwf] at hbound
    norm_num at hbound
    linarith
  · obtain ⟨hd,hw⟩ := h2 B hBF hcard
    rw [hdf,hd,hwf] at hbound
    norm_num at hbound
    have hp0 : 0 ≤ p := by linarith
    have hpw : p * ((2765:ℝ)/5832) ≤ p * w (F \ B) :=
      mul_le_mul_of_nonneg_left hw hp0
    have hpnum : (5:ℝ)/8 * ((2765:ℝ)/5832) < p * ((2765:ℝ)/5832) :=
      mul_lt_mul_of_pos_right hp (by norm_num)
    have harr : (8:ℝ)/27 < (5:ℝ)/8 * ((2765:ℝ)/5832) := by norm_num
    linarith
