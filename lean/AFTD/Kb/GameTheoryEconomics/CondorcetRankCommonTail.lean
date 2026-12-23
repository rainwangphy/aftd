import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankCommonResidual
import AFTD.Kb.GameTheoryEconomics.CondorcetRankHighSaturationObstruction
import AFTD.Kb.GameTheoryEconomics.CondorcetRankRedrawExcess

/-!
# condorcet_rank_common_tail

Topic: social_choice   Node: b0ad9a29a3d9

Provenance: helper lemma. OP-4157, IN-2651. Four-seat opposition in https://hexagonmath.org/pdf/2611.00898v1. The rank calculations continue state/campaigns/condorcet_four_tools/redraw_gain.md.

In the common fallback model let S and E be the total and upper tail deficits, respectively, and T be the conditional probability of copying in that tail at a specified shared rank. The conditional output CDF times S equals S times one minus T with the row multiplier times E subtracted. It is at least (1−T)(S−E).
-/

theorem condorcet_rank_common_tail
    (n : ℕ) (h : ℝ) (hh : 0<h) (F Y : RankHigh.Profile)
    (sat : RankHigh.Saturates n h F Y)
    (mono : ∀ x < n, ∀ i < n, 0 ≤ RankHigh.delta F x i)
    (c q : ℕ → ℝ) (cp : ∀ x < n, 0 ≤ c x) (qp : ∀ i < n, 0 ≤ q i)
    (qn : (∑ i ∈ Finset.range n, q i) = 1)
    (law : ∀ x < n, ∀ i < n,
      RankHigh.delta Y x i = RankHigh.delta F x i / max 1 (RankCooling.density n h F i) + c x * q i)
    (x : ℕ) (xn : x < n) (m : ℕ) (mn : m ≤ n) :
    let e := fun i => max 0 (h - RankHigh.mass n h F i)
    let S := ∑ i ∈ Finset.range n, e i
    let E := ∑ i ∈ Finset.Ico m n, e i
    let T := ∑ i ∈ Finset.Ico m n, RankHigh.delta F x i / max 1 (RankCooling.density n h F i)
    (1-T)*(S-E) ≤ S * Y x m ∧ S * Y x m = S * (1-T) - c x * E := by
  intro e S E T
  have h_res := condorcet_rank_common_residual n h hh F Y sat mono c q cp qp qn law
  have h_Sq : ∀ i < n, S * q i = e i := h_res.2.2
  have h_E : E = S * ∑ i ∈ Finset.Ico m n, q i := by
    dsimp [E]
    have h_step : (∑ i ∈ Finset.Ico m n, e i) = ∑ i ∈ Finset.Ico m n, S * q i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact (h_Sq i hi.2).symm
    rw [h_step, ← Finset.mul_sum]
  have h_tel : (∑ i ∈ Finset.Ico m n, RankHigh.delta Y x i) = 1 - Y x m := by
    have h1 : (∑ i ∈ Finset.Ico m n, RankHigh.delta Y x i) = Y x n - Y x m := by
      dsimp [RankHigh.delta]
      exact Finset.sum_Ico_sub (fun i => Y x i) mn
    rw [h1, sat.full x xn]
  have h_decomp : (∑ i ∈ Finset.Ico m n, RankHigh.delta Y x i) =
      T + c x * ∑ i ∈ Finset.Ico m n, q i := by
    dsimp [T]
    have h_term : ∀ i ∈ Finset.Ico m n, RankHigh.delta Y x i =
        RankHigh.delta F x i / max 1 (RankCooling.density n h F i) + c x * q i := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact law x xn i hi.2
    rw [Finset.sum_congr rfl h_term, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h_comb : 1 - Y x m = T + c x * ∑ i ∈ Finset.Ico m n, q i := by
    rw [← h_tel, h_decomp]
  have h_id : S * Y x m = S * (1 - T) - c x * E := by
    have h_mul : S * (1 - Y x m) = S * T + c x * E := by
      calc S * (1 - Y x m) = S * (T + c x * ∑ i ∈ Finset.Ico m n, q i) := by rw [h_comb]
      _ = S * T + c x * (S * ∑ i ∈ Finset.Ico m n, q i) := by ring
      _ = S * T + c x * E := by rw [← h_E]
    linarith
  set term := fun i => RankHigh.delta F x i / max 1 (RankCooling.density n h F i)
  have h_term_nonneg : ∀ i < n, 0 ≤ term i := by
    intro i hi
    apply div_nonneg (mono x xn i hi)
    apply le_trans (by linarith : (0 : ℝ) ≤ 1) (le_max_left 1 _)
  have h_range_sum : (∑ i ∈ Finset.range n, RankHigh.delta Y x i) =
      (∑ i ∈ Finset.range n, term i) + c x := by
    have h_split : ∀ i ∈ Finset.range n, RankHigh.delta Y x i = term i + c x * q i := by
      intro i hi
      rw [Finset.mem_range] at hi
      exact law x xn i hi
    rw [Finset.sum_congr rfl h_split, Finset.sum_add_distrib, ← Finset.mul_sum, qn, mul_one]
  have h_tel_range : (∑ i ∈ Finset.range n, RankHigh.delta Y x i) = 1 - Y x 0 := by
    have h1 : (∑ i ∈ Finset.range n, RankHigh.delta Y x i) = Y x n - Y x 0 := by
      dsimp [RankHigh.delta]
      exact Finset.sum_range_sub (fun i => Y x i) n
    rw [h1, sat.full x xn]
  have h_Y0_nonneg : 0 ≤ Y x 0 := sat.pos x xn 0 (Nat.zero_le n)
  have h_sum_le_one : (∑ i ∈ Finset.range n, term i) + c x ≤ 1 := by
    linarith [h_range_sum, h_tel_range]
  have h_sub : Finset.Ico m n ⊆ Finset.range n := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_range]
    exact hi.2
  have h_T_le : T ≤ ∑ i ∈ Finset.range n, term i := by
    dsimp [T, term]
    apply Finset.sum_le_sum_of_subset_of_nonneg h_sub
    intro i hi _
    rw [Finset.mem_range] at hi
    exact h_term_nonneg i hi
  have h_cx_le : c x ≤ 1 - T := by linarith
  have h_E_nonneg : 0 ≤ E := by
    dsimp [E, e]
    apply Finset.sum_nonneg
    intro i _
    exact le_max_left 0 _
  have h_ineq : (1 - T) * (S - E) ≤ S * Y x m := by
    have : (1 - T) * (S - E) ≤ S * (1 - T) - c x * E := by
      have : c x * E ≤ (1 - T) * E := mul_le_mul_of_nonneg_right h_cx_le h_E_nonneg
      linarith
    linarith [h_id]
  exact ⟨h_ineq, h_id⟩
