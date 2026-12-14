import AFTD.Prelude
import AFTD.Kb.Tcs.WseptStaircaseLK

/-!
# op3556_candidate_extremizer_cost_identity

Topic: approximation   Node: f7cd9bcab142

Provenance: helper lemma. arXiv:2611.30731; Open Problem OP-3556

For every natural number k ≥ 2 and every positive real number q > 0, setting L = wsept_staircase_L_k k q, the greedy integral cost J_G = q * (k + 1/k + L^2) + L + (k - 1) / (2 * k) and comparator integral cost J_M = q * (k + 1/k + L^2) + 1 satisfy J_G = (1 + 1 / (2 * q * L)) * J_M.
-/

/-- Exact ratio identity for the candidate extremizer on k+1 machines. -/
theorem op3556_candidate_extremizer_cost_identity
    (k : ℕ) (hk : 2 ≤ k) (q : ℝ) (hq : 0 < q) :
    let L := wsept_staircase_L_k k q
    let J_G := q * ((k : ℝ) + 1 / (k : ℝ) + L^2) + L + ((k : ℝ) - 1) / (2 * (k : ℝ))
    let J_M := q * ((k : ℝ) + 1 / (k : ℝ) + L^2) + 1
    J_G = (1 + 1 / (2 * q * L)) * J_M := by
  intro L J_G J_M
  set a : ℝ := (1 + 1 / (k : ℝ)) / 2
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hpos : 0 ≤ a^2 + (k : ℝ) + 1 / (k : ℝ) + 1 / q := by positivity
  have hL : L - a = Real.sqrt (a^2 + (k : ℝ) + 1 / (k : ℝ) + 1 / q) := by
    dsimp [L, wsept_staircase_L_k, a]
    ring
  have hL_sq : (L - a)^2 = a^2 + (k : ℝ) + 1 / (k : ℝ) + 1 / q := by
    rw [hL, Real.sq_sqrt hpos]
  have hL_pos : 0 < L := by
    dsimp [L, wsept_staircase_L_k]
    have ha : 0 < (1 + (1 : ℝ) / k) / 2 := by positivity
    have h_sqrt : 0 ≤ Real.sqrt (((1 + (1 : ℝ) / k) / 2) ^ 2 + (k : ℝ) + 1 / (k : ℝ) + 1 / q) := Real.sqrt_nonneg _
    linarith
  have hJM : q * ((k : ℝ) + 1 / (k : ℝ) + L^2) + 1 = 2 * q * L * (L - a) := by
    have h1 : (k : ℝ) + 1 / (k : ℝ) = (L - a)^2 - a^2 - 1 / q := by
      linarith [hL_sq]
    rw [h1]
    have hqinv : q * (1 / q) = 1 := mul_one_div_cancel hq0
    calc q * ((L - a)^2 - a^2 - 1 / q + L^2) + 1
      _ = q * ((L - a)^2 - a^2 + L^2) - q * (1 / q) + 1 := by ring
      _ = q * ((L - a)^2 - a^2 + L^2) - 1 + 1 := by rw [hqinv]
      _ = 2 * q * L * (L - a) := by ring
  have h2qL : 2 * q * L ≠ 0 := by positivity
  have hinv : (1 / (2 * q * L)) * J_M = L - a := by
    dsimp [J_M]
    rw [hJM]
    have hcancel : (1 / (2 * q * L)) * (2 * q * L * (L - a)) = (1 / (2 * q * L) * (2 * q * L)) * (L - a) := by ring
    rw [hcancel, one_div_mul_cancel h2qL, one_mul]
  have h_a_sub : 1 - a = ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
    dsimp [a]
    field_simp
    ring
  dsimp [J_G, J_M]
  calc
    q * ((k : ℝ) + 1 / (k : ℝ) + L^2) + L + ((k : ℝ) - 1) / (2 * (k : ℝ))
      = (q * ((k : ℝ) + 1 / (k : ℝ) + L^2) + 1) + (L - a) := by
        rw [← h_a_sub]
        ring
    _ = (q * ((k : ℝ) + 1 / (k : ℝ) + L^2) + 1) + (1 / (2 * q * L)) * (q * ((k : ℝ) + 1 / (k : ℝ) + L^2) + 1) := by
        rw [← hinv]
    _ = (1 + 1 / (2 * q * L)) * (q * ((k : ℝ) + 1 / (k : ℝ) + L^2) + 1) := by ring
