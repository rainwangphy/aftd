import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainReflectedTrialDoubling
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cradle_trial_weight_tails

Topic: classical_mechanics   Node: 02c5bca5c90f

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. For j≥0 bound the weight by 4J times 1/(J+j)−1/(J+j+1) and telescope. For the upper tail start at floor(RJ)+1. For j<J/R count at most J/R+1≤2J/R indices and use 1/J.

For real 1≤R≤J let wⱼ=J/(J²+j²). For any natural N, the sum over j<N is at most 4 and the part with j<J/R or j>RJ sums to at most 6/R.
-/

theorem cradle_trial_weight_tails_quad (J : ℝ) (j : ℝ) (hJ : 1 ≤ J) (hj : 0 ≤ j) (hj1 : j = 0 ∨ 1 ≤ j) :
    (J + j) * (J + j + 1) ≤ 4 * (J^2 + j^2) := by
  have h1 : 4 * (J^2 + j^2) - (J + j) * (J + j + 1) = (J - j)^2 + J * (2 * J - 1) + j * (2 * j - 1) := by ring
  have h2 : 0 ≤ (J - j)^2 := sq_nonneg _
  have h3 : 0 ≤ J * (2 * J - 1) := by
    have : 0 ≤ J := by linarith
    have : 0 ≤ 2 * J - 1 := by linarith
    nlinarith
  have h4 : 0 ≤ j * (2 * j - 1) := by
    rcases hj1 with rfl | hj1'
    · simp
    · have : 0 ≤ 2 * j - 1 := by linarith
      nlinarith
  linarith

theorem cradle_trial_weight_tails_weight_bound (J : ℝ) (j : ℕ) (hJ : 1 ≤ J) :
    J / (J^2 + (j : ℝ)^2) ≤ 4 * J * (1 / (J + j) - 1 / (J + j + 1)) := by
  have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hj1 : (j : ℝ) = 0 ∨ 1 ≤ (j : ℝ) := by
    cases j with
    | zero => left; exact Nat.cast_zero
    | succ j' => right; push_cast; linarith
  have hq := cradle_trial_weight_tails_quad J (j : ℝ) hJ hj0 hj1
  have h_diff : 1 / (J + (j:ℝ)) - 1 / (J + (j:ℝ) + 1) = 1 / ((J + j) * (J + j + 1)) := by
    have p1 : J + (j:ℝ) ≠ 0 := by linarith
    have p2 : J + (j:ℝ) + 1 ≠ 0 := by linarith
    rw [div_sub_div _ _ p1 p2]
    ring
  rw [h_diff]
  have p1 : 0 < J := by linarith
  have p2 : 0 < J^2 + (j:ℝ)^2 := by
    have : 0 < J^2 := by positivity
    positivity
  have p3 : 0 < (J + (j:ℝ)) * (J + (j:ℝ) + 1) := by positivity
  rw [mul_one_div]
  rw [div_le_div_iff₀ p2 p3]
  nlinarith

theorem cradle_trial_weight_tails_sum_Ico_telescope (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, (f k - f (k + 1)) = f m - f n := by
  rw [Finset.sum_Ico_eq_sub _ h]
  rw [Finset.sum_range_sub' f n]
  rw [Finset.sum_range_sub' f m]
  ring

theorem cradle_trial_weight_tails {J R : ℝ} (pR : 1 ≤ R) (pJ : R ≤ J) (N : ℕ) :
    let w := fun j : ℕ => J/(J^2+(j:ℝ)^2)
    (∑ j ∈ Finset.range N, w j) ≤ 4 ∧
    (∑ j ∈ (Finset.range N).filter (fun j : ℕ => (j:ℝ) < J/R ∨ R*J < j), w j) ≤ 6/R := by
  intro w
  have hposR : 0 < R := by linarith
  have hposJ : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have _h1_div : 1 ≤ J / R := by
    rw [le_div_iff₀ hposR]
    linarith
  have hRJ : 0 ≤ R * J := by positivity
  have h_w_le : ∀ j ∈ Finset.range N, w j ≤ 4 * J * (1 / (J + (j:ℝ)) - 1 / (J + ((j + 1 : ℕ) : ℝ))) := by
    intro j _
    dsimp [w]
    have : J + ((j + 1 : ℕ) : ℝ) = J + (j : ℝ) + 1 := by push_cast; ring
    rw [this]
    exact cradle_trial_weight_tails_weight_bound J j hJ1
  have h_sum_total : (∑ j ∈ Finset.range N, w j) ≤ 4 := by
    have h_sum := Finset.sum_le_sum h_w_le
    have h_pull : (∑ j ∈ Finset.range N, 4 * J * (1 / (J + (j:ℝ)) - 1 / (J + (((j + 1 : ℕ) : ℝ))))) =
        4 * J * ∑ j ∈ Finset.range N, (1 / (J + (j:ℝ)) - 1 / (J + (((j + 1 : ℕ) : ℝ)))) := by
      rw [← Finset.mul_sum]
    rw [h_pull] at h_sum
    have h_tele := Finset.sum_range_sub' (fun j : ℕ => 1 / (J + (j : ℝ))) N
    rw [h_tele] at h_sum
    have _h_pos : 0 ≤ 1 / (J + (N : ℝ)) := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have : 0 < J + (N : ℝ) := by linarith
      positivity
    have _h_cancel : 4 * J * (1 / J) = 4 := by
      have : J ≠ 0 := by linarith
      field_simp
    simp only [Nat.cast_zero, add_zero] at h_sum
    nlinarith
  refine ⟨h_sum_total, ?_⟩
  let S1 := (Finset.range N).filter (fun j : ℕ => (j:ℝ) < J/R)
  let S2 := (Finset.range N).filter (fun j : ℕ => R*J < (j:ℝ))
  have h_disj : Disjoint S1 S2 := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    have h_le : J / R ≤ R * J := by
      rw [div_le_iff₀ hposR]
      have : J * 1 ≤ J * (R * R) := by
        apply mul_le_mul_of_nonneg_left
        · nlinarith
        · linarith
      linarith
    linarith
  have h_filter_or : (Finset.range N).filter (fun j : ℕ => (j:ℝ) < J/R ∨ R*J < j) = S1 ∪ S2 := by
    exact Finset.filter_or _ _ (Finset.range N)
  rw [h_filter_or, Finset.sum_union h_disj]
  have h_sum_S1 : (∑ j ∈ S1, w j) ≤ 2 / R := by
    have h_le : ∀ j ∈ S1, w j ≤ 1 / J := by
      intro j _
      dsimp [w]
      have p2 : 0 < J^2 + (j:ℝ)^2 := by positivity
      rw [div_le_div_iff₀ p2 hposJ]
      nlinarith [sq_nonneg (j : ℝ)]
    have h_sum := Finset.sum_le_sum h_le
    have h_const : (∑ j ∈ S1, (1 / J : ℝ)) = S1.card * (1 / J) := by simp
    rw [h_const] at h_sum
    have h_sub : S1 ⊆ Finset.range (Nat.ceil (J / R)) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_range]
      exact Nat.lt_ceil.mpr hj.2
    have h_card : S1.card ≤ Nat.ceil (J / R) := by
      have := Finset.card_le_card h_sub
      simpa using this
    have h_card_real : (S1.card : ℝ) ≤ 2 * (J / R) := by
      have h_ceil : (Nat.ceil (J / R) : ℝ) ≤ 2 * (J / R) := by
        have hc := Nat.ceil_lt_add_one (by linarith : 0 ≤ J / R)
        linarith
      have : (S1.card : ℝ) ≤ (Nat.ceil (J / R) : ℝ) := by exact_mod_cast h_card
      linarith
    have h_prod : (S1.card : ℝ) * (1 / J) ≤ 2 / R := by
      have : (S1.card : ℝ) * (1 / J) ≤ (2 * (J / R)) * (1 / J) := by
        apply mul_le_mul_of_nonneg_right h_card_real
        positivity
      have : (2 * (J / R)) * (1 / J) = 2 / R := by field_simp
      linarith
    linarith
  have h_sum_S2 : (∑ j ∈ S2, w j) ≤ 4 / R := by
    let j0 := Nat.floor (R * J) + 1
    have h_set : S2 = Finset.Ico j0 N := by
      ext j
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      rw [← Nat.floor_lt hRJ, Nat.lt_iff_add_one_le]
      tauto
    rw [h_set]
    by_cases hle : j0 ≤ N
    · have hw_ico : ∀ j ∈ Finset.Ico j0 N, w j ≤ 4 * J * (1 / (J + (j:ℝ)) - 1 / (J + ((j + 1 : ℕ) : ℝ))) := by
        intro j _
        dsimp [w]
        have : J + ((j + 1 : ℕ) : ℝ) = J + (j : ℝ) + 1 := by push_cast; ring
        rw [this]
        exact cradle_trial_weight_tails_weight_bound J j hJ1
      have h_sum := Finset.sum_le_sum hw_ico
      have h_pull : (∑ j ∈ Finset.Ico j0 N, 4 * J * (1 / (J + (j:ℝ)) - 1 / (J + (((j + 1 : ℕ) : ℝ))))) =
          4 * J * ∑ j ∈ Finset.Ico j0 N, (1 / (J + (j:ℝ)) - 1 / (J + (((j + 1 : ℕ) : ℝ)))) := by
        rw [← Finset.mul_sum]
      rw [h_pull] at h_sum
      have h_tele := cradle_trial_weight_tails_sum_Ico_telescope (fun j : ℕ => 1 / (J + (j : ℝ))) hle
      rw [h_tele] at h_sum
      have hj0_lt : R * J < (j0 : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (R * J)
      have hj0_pos : 0 < J + (j0 : ℝ) := by
        have : 0 < R * J := mul_pos hposR hposJ
        linarith
      have _hN_pos : 0 ≤ 1 / (J + (N : ℝ)) := by
        have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have : 0 < J + (N : ℝ) := by linarith
        positivity
      have h_bound : 4 * J * (1 / (J + (j0 : ℝ))) ≤ 4 / R := by
        rw [mul_one_div]
        rw [div_le_div_iff₀ hj0_pos hposR]
        nlinarith
      have h_sub_le : 1 / (J + (j0 : ℝ)) - 1 / (J + (N : ℝ)) ≤ 1 / (J + (j0 : ℝ)) := by linarith
      have : 4 * J * (1 / (J + (j0 : ℝ)) - 1 / (J + (N : ℝ))) ≤ 4 * J * (1 / (J + (j0 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left h_sub_le
        positivity
      linarith
    · have hNle : N ≤ j0 := by linarith
      have : Finset.Ico j0 N = ∅ := Finset.Ico_eq_empty_of_le hNle
      rw [this, Finset.sum_empty]
      positivity
  have : 2 / R + 4 / R = 6 / R := by ring
  linarith
