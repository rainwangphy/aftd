import AFTD.Prelude
import AFTD.Kb.Tcs.WseptStaircaseLK
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# wsept_level_minimum

Topic: approximation   Node: b578a7cbcb58

Provenance: helper lemma. OP-3624, integral WSEPT comparison and sharp independent three-wave lists. Related to arXiv:2611.30731, Theorem 3 and Lemma 4.

For every positive real q, the staircase levels attain their minimum over integer indices from two onward.
-/

lemma wsept_level_minimum_staircase_ge_sqrt (j : ℕ) (hj : 1 ≤ j) (q : ℝ) (hq : 0 < q) :
    Real.sqrt (j : ℝ) ≤ wsept_staircase_L_k j q := by
  dsimp [wsept_staircase_L_k]
  have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hjpos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have ha0 : 0 ≤ (1 + 1 / (j : ℝ)) / 2 := by positivity
  have hrad : (j : ℝ) ≤ ((1 + 1 / (j : ℝ)) / 2)^2 + (j : ℝ) + 1 / (j : ℝ) + 1 / q := by
    have h1 : 0 ≤ ((1 + 1 / (j : ℝ)) / 2)^2 := by positivity
    have h2 : 0 ≤ 1 / (j : ℝ) := by positivity
    have h3 : 0 ≤ 1 / q := by positivity
    linarith
  have hsqrt : Real.sqrt (j : ℝ) ≤ Real.sqrt (((1 + 1 / (j : ℝ)) / 2)^2 + (j : ℝ) + 1 / (j : ℝ) + 1 / q) :=
    Real.sqrt_le_sqrt hrad
  linarith

theorem wsept_level_minimum (q : ℝ) (hq : 0 < q) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ j : ℕ, 2 ≤ j → wsept_staircase_L_k k q ≤ wsept_staircase_L_k j q := by
  let N := Nat.ceil (wsept_staircase_L_k 2 q)
  let M := max 2 (N ^ 2)
  have hM : 2 ≤ M := le_max_left 2 (N ^ 2)
  have hM_N : N ^ 2 ≤ M := le_max_right 2 (N ^ 2)
  have hnonempty : (Finset.Icc 2 M).Nonempty := ⟨2, by simp [hM]⟩
  obtain ⟨k, hk_in, hk_min⟩ := (Finset.Icc 2 M).exists_min_image (fun i => wsept_staircase_L_k i q) hnonempty
  rw [Finset.mem_Icc] at hk_in
  refine ⟨k, hk_in.1, fun j hj => ?_⟩
  by_cases hjM : j ≤ M
  · have hj_in : j ∈ Finset.Icc 2 M := by rw [Finset.mem_Icc]; exact ⟨hj, hjM⟩
    exact hk_min j hj_in
  · have hjM' : M < j := not_le.mp hjM
    have h2_in : 2 ∈ Finset.Icc 2 M := by rw [Finset.mem_Icc]; exact ⟨le_rfl, hM⟩
    have hk2 : wsept_staircase_L_k k q ≤ wsept_staircase_L_k 2 q := hk_min 2 h2_in
    have hN_le_j : N ^ 2 ≤ j := le_trans hM_N (le_of_lt hjM')
    have hj_pos : 1 ≤ j := by linarith
    have hsqrt_le_L : Real.sqrt (j : ℝ) ≤ wsept_staircase_L_k j q :=
      wsept_level_minimum_staircase_ge_sqrt j hj_pos q hq
    have hN_le_sqrt : (N : ℝ) ≤ Real.sqrt (j : ℝ) := by
      have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
      have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
      rw [Real.le_sqrt hN0 hj0]
      exact_mod_cast hN_le_j
    have hL2_le_N : wsept_staircase_L_k 2 q ≤ (N : ℝ) := Nat.le_ceil _
    have h2_le_j : wsept_staircase_L_k 2 q ≤ wsept_staircase_L_k j q := by
      linarith
    linarith
