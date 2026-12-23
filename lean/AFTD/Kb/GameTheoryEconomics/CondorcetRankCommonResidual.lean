import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankRedrawExcess
import AFTD.Kb.GameTheoryEconomics.CondorcetRankHighSaturationObstruction

/-!
# condorcet_rank_common_residual

Topic: social_choice   Node: 197c35f17cb1

Provenance: helper lemma. OP-4157, IN-2651. Four-seat opposition in https://hexagonmath.org/pdf/2611.00898v1. The rank calculations continue state/campaigns/condorcet_four_tools/redraw_gain.md.

For a saturated uniform transition with a common fallback distribution, each row multiplier is at most one. The total deficit S is the average multiplier. At each rank the deficit is S times the fallback probability, including when S vanishes.
-/

lemma condorcet_rank_common_residual_mass_div_max_density (h m : ℝ) (hh : 0 < h) :
    h - m / max 1 (m / h) = max 0 (h - m) := by
  rcases le_total (m / h) 1 with hle | hle
  · rw [max_eq_left hle, div_one]
    have hm : m ≤ h := (div_le_one hh).mp hle
    have : 0 ≤ h - m := by linarith
    rw [max_eq_right this]
  · rw [max_eq_right hle]
    have hm : 0 < m := by
      have : 0 < m / h := by linarith
      exact (div_pos_iff_of_pos_right hh).mp this
    have hd : m / (m / h) = h := by
      rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ (ne_of_gt hm)]
    rw [hd, sub_self]
    have : h - m ≤ 0 := by
      have : h ≤ m := (one_le_div hh).mp hle
      linarith
    rw [max_eq_left this]

lemma condorcet_rank_common_residual_sum_prob_delta_div (n : ℕ) (h : ℝ) (F : RankHigh.Profile) (i : ℕ) :
    (∑ x ∈ Finset.range n, RankHigh.prob h x * (RankHigh.delta F x i / max 1 (RankCooling.density n h F i))) =
    RankHigh.mass n h F i / max 1 (RankCooling.density n h F i) := by
  dsimp [RankHigh.mass]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma condorcet_rank_common_residual_sum_prob_c_q (n : ℕ) (h : ℝ) (c q : ℕ → ℝ) (i : ℕ) :
    (∑ x ∈ Finset.range n, RankHigh.prob h x * (c x * q i)) =
    (∑ x ∈ Finset.range n, RankHigh.prob h x * c x) * q i := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem condorcet_rank_common_residual
    (n : ℕ) (h : ℝ) (hh : 0<h) (F Y : RankHigh.Profile)
    (sat : RankHigh.Saturates n h F Y)
    (mono : ∀ x < n, ∀ i < n, 0 ≤ RankHigh.delta F x i)
    (c q : ℕ → ℝ) (cp : ∀ x < n, 0 ≤ c x) (qp : ∀ i < n, 0 ≤ q i)
    (qn : (∑ i ∈ Finset.range n, q i) = 1)
    (law : ∀ x < n, ∀ i < n,
      RankHigh.delta Y x i = RankHigh.delta F x i / max 1 (RankCooling.density n h F i) + c x * q i) :
    let e := fun i => max 0 (h - RankHigh.mass n h F i)
    let S := ∑ i ∈ Finset.range n, e i
    (∀ x < n, c x ≤ 1) ∧
    S = ∑ x ∈ Finset.range n, RankHigh.prob h x * c x ∧
    ∀ i < n, S * q i = e i := by
  intro e S
  have h_cx : ∀ x < n, c x ≤ 1 := by
    intro x hx
    have h_sum : c x = ∑ i ∈ Finset.range n, c x * q i := by
      rw [← Finset.mul_sum, qn, mul_one]
    have h_le : (∑ i ∈ Finset.range n, c x * q i) ≤ ∑ i ∈ Finset.range n, RankHigh.delta Y x i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mem_range] at hi
      rw [law x hx i hi]
      have hm : 0 ≤ RankHigh.delta F x i / max 1 (RankCooling.density n h F i) := by
        apply div_nonneg (mono x hx i hi)
        apply le_trans (by linarith : (0 : ℝ) ≤ 1) (le_max_left 1 _)
      linarith
    have h_tel : (∑ i ∈ Finset.range n, RankHigh.delta Y x i) = Y x n - Y x 0 := by
      dsimp [RankHigh.delta]
      exact Finset.sum_range_sub (fun i => Y x i) n
    have h_pos : 0 ≤ Y x 0 := sat.pos x hx 0 (Nat.zero_le n)
    have h_full : Y x n = 1 := sat.full x hx
    linarith
  set C := ∑ x ∈ Finset.range n, RankHigh.prob h x * c x
  have h_eq : ∀ i < n, C * q i = e i := by
    intro i hi
    have h_mass : RankHigh.mass n h Y i = h := sat.uniform i hi
    dsimp [RankHigh.mass] at h_mass
    have h_exp : (∑ x ∈ Finset.range n, RankHigh.prob h x * RankHigh.delta Y x i) =
        (RankHigh.mass n h F i / max 1 (RankCooling.density n h F i)) + C * q i := by
      have h_term : ∀ x ∈ Finset.range n, RankHigh.prob h x * RankHigh.delta Y x i =
          RankHigh.prob h x * (RankHigh.delta F x i / max 1 (RankCooling.density n h F i)) +
          RankHigh.prob h x * (c x * q i) := by
        intro x hx
        rw [Finset.mem_range] at hx
        rw [law x hx i hi]
        ring
      rw [Finset.sum_congr rfl h_term, Finset.sum_add_distrib,
          condorcet_rank_common_residual_sum_prob_delta_div,
          condorcet_rank_common_residual_sum_prob_c_q]
    rw [h_exp] at h_mass
    have h_Cq : C * q i = h - RankHigh.mass n h F i / max 1 (RankCooling.density n h F i) := by
      linarith
    rw [h_Cq]
    dsimp [e, RankCooling.density]
    exact condorcet_rank_common_residual_mass_div_max_density h (RankHigh.mass n h F i) hh
  have h_S : S = C := by
    dsimp [S]
    have : (∑ i ∈ Finset.range n, e i) = ∑ i ∈ Finset.range n, C * q i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [h_eq i hi]
    rw [this, ← Finset.mul_sum, qn, mul_one]
  refine ⟨h_cx, h_S, ?_⟩
  intro i hi
  rw [h_S, h_eq i hi]
