import AFTD.Prelude
import AFTD.Kb.Tcs.IteratedThreeWheelPoly
import AFTD.Kb.Tcs.IteratedThreeWheelEvalNeighborProductNeg
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# iterated_three_wheel_eval_neg_tenth_alternating

Topic: combinatorics   Node: 0e12a52c7c1a

Provenance: formalization of a published result. Source: arXiv:2612.06072, proof of Lemma 2.3

For every integer $n \ge 1$, the values of consecutive iterated 3-wheel genus polynomials at $-1/10$ have opposite signs: $W_n(-1/10) W_{n+1}(-1/10) < 0$.
-/

noncomputable def iterated_three_wheel_eval_neg_tenth_alternating_W_val (n : ℕ) : ℝ :=
  Polynomial.eval (-1 / 10 : ℝ) (iterated_three_wheel_poly n)

noncomputable def iterated_three_wheel_eval_neg_tenth_alternating_v_val (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * iterated_three_wheel_eval_neg_tenth_alternating_W_val n

lemma iterated_three_wheel_eval_neg_tenth_alternating_v_val_recurrence (k : ℕ) :
    iterated_three_wheel_eval_neg_tenth_alternating_v_val (k + 3) =
      (67 / 5 : ℝ) * iterated_three_wheel_eval_neg_tenth_alternating_v_val (k + 2) -
      (5373 / 125 : ℝ) * iterated_three_wheel_eval_neg_tenth_alternating_v_val (k + 1) -
      (15309 / 1250 : ℝ) * iterated_three_wheel_eval_neg_tenth_alternating_v_val k := by
  have hW := eval_iterated_three_wheel_poly_add_three k (-1 / 10 : ℝ)
  dsimp [iterated_three_wheel_eval_neg_tenth_alternating_v_val,
         iterated_three_wheel_eval_neg_tenth_alternating_W_val] at *
  have hpow1 : (-1 : ℝ) ^ (k + 3 + 1) = - (-1 : ℝ) ^ (k + 2 + 1) := by
    have : k + 3 + 1 = (k + 2 + 1) + 1 := rfl
    rw [this, pow_succ]; ring
  have hpow2 : (-1 : ℝ) ^ (k + 1 + 1) = - (-1 : ℝ) ^ (k + 2 + 1) := by
    have : k + 2 + 1 = (k + 1 + 1) + 1 := rfl
    rw [this, pow_succ]; ring
  have hpow0 : (-1 : ℝ) ^ (k + 1) = (-1 : ℝ) ^ (k + 2 + 1) := by
    have : k + 2 + 1 = (k + 1) + 2 := by omega
    rw [this, pow_add]; ring
  linear_combination -((-1 : ℝ) ^ (k + 2 + 1)) * hW

lemma iterated_three_wheel_eval_neg_tenth_alternating_step_lemma (k : ℕ)
    (h1 : 0 < iterated_three_wheel_eval_neg_tenth_alternating_v_val k ∧
          7 * iterated_three_wheel_eval_neg_tenth_alternating_v_val k ≤
            iterated_three_wheel_eval_neg_tenth_alternating_v_val (k + 1))
    (h2 : 0 < iterated_three_wheel_eval_neg_tenth_alternating_v_val (k + 1) ∧
          7 * iterated_three_wheel_eval_neg_tenth_alternating_v_val (k + 1) ≤
            iterated_three_wheel_eval_neg_tenth_alternating_v_val (k + 2)) :
    0 < iterated_three_wheel_eval_neg_tenth_alternating_v_val (k + 2) ∧
    7 * iterated_three_wheel_eval_neg_tenth_alternating_v_val (k + 2) ≤
      iterated_three_wheel_eval_neg_tenth_alternating_v_val (k + 3) := by
  have hrec := iterated_three_wheel_eval_neg_tenth_alternating_v_val_recurrence k
  have hv2_pos : 0 < iterated_three_wheel_eval_neg_tenth_alternating_v_val (k + 2) := by linarith
  refine ⟨hv2_pos, ?_⟩
  have hle1 : iterated_three_wheel_eval_neg_tenth_alternating_v_val (k + 1) ≤
      (1 / 7 : ℝ) * iterated_three_wheel_eval_neg_tenth_alternating_v_val (k + 2) := by linarith
  have hle0 : iterated_three_wheel_eval_neg_tenth_alternating_v_val k ≤
      (1 / 49 : ℝ) * iterated_three_wheel_eval_neg_tenth_alternating_v_val (k + 2) := by linarith
  nlinarith

lemma iterated_three_wheel_eval_neg_tenth_alternating_v_val_one :
    iterated_three_wheel_eval_neg_tenth_alternating_v_val 1 = 3 / 10 := by
  dsimp [iterated_three_wheel_eval_neg_tenth_alternating_v_val,
         iterated_three_wheel_eval_neg_tenth_alternating_W_val]
  rw [eval_iterated_three_wheel_poly_one]
  norm_num

lemma iterated_three_wheel_eval_neg_tenth_alternating_v_val_two :
    iterated_three_wheel_eval_neg_tenth_alternating_v_val 2 = 271 / 125 := by
  dsimp [iterated_three_wheel_eval_neg_tenth_alternating_v_val,
         iterated_three_wheel_eval_neg_tenth_alternating_W_val]
  rw [eval_iterated_three_wheel_poly_two]
  norm_num

lemma iterated_three_wheel_eval_neg_tenth_alternating_v_val_three :
    iterated_three_wheel_eval_neg_tenth_alternating_v_val 3 = 10381 / 625 := by
  dsimp [iterated_three_wheel_eval_neg_tenth_alternating_v_val,
         iterated_three_wheel_eval_neg_tenth_alternating_W_val]
  have h := eval_iterated_three_wheel_poly_add_three 0 (-1 / 10 : ℝ)
  rw [eval_iterated_three_wheel_poly_two, eval_iterated_three_wheel_poly_one,
      eval_iterated_three_wheel_poly_zero] at h
  rw [h]
  norm_num

lemma iterated_three_wheel_eval_neg_tenth_alternating_base_one :
    0 < iterated_three_wheel_eval_neg_tenth_alternating_v_val 1 ∧
    7 * iterated_three_wheel_eval_neg_tenth_alternating_v_val 1 ≤
      iterated_three_wheel_eval_neg_tenth_alternating_v_val 2 := by
  rw [iterated_three_wheel_eval_neg_tenth_alternating_v_val_one,
      iterated_three_wheel_eval_neg_tenth_alternating_v_val_two]
  norm_num

lemma iterated_three_wheel_eval_neg_tenth_alternating_base_two :
    0 < iterated_three_wheel_eval_neg_tenth_alternating_v_val 2 ∧
    7 * iterated_three_wheel_eval_neg_tenth_alternating_v_val 2 ≤
      iterated_three_wheel_eval_neg_tenth_alternating_v_val 3 := by
  rw [iterated_three_wheel_eval_neg_tenth_alternating_v_val_two,
      iterated_three_wheel_eval_neg_tenth_alternating_v_val_three]
  norm_num

lemma iterated_three_wheel_eval_neg_tenth_alternating_v_val_ind (m : ℕ) :
    (0 < iterated_three_wheel_eval_neg_tenth_alternating_v_val (m + 1) ∧
     7 * iterated_three_wheel_eval_neg_tenth_alternating_v_val (m + 1) ≤
       iterated_three_wheel_eval_neg_tenth_alternating_v_val (m + 2)) ∧
    (0 < iterated_three_wheel_eval_neg_tenth_alternating_v_val (m + 2) ∧
     7 * iterated_three_wheel_eval_neg_tenth_alternating_v_val (m + 2) ≤
       iterated_three_wheel_eval_neg_tenth_alternating_v_val (m + 3)) := by
  induction m with
  | zero =>
    exact ⟨iterated_three_wheel_eval_neg_tenth_alternating_base_one,
           iterated_three_wheel_eval_neg_tenth_alternating_base_two⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := iterated_three_wheel_eval_neg_tenth_alternating_step_lemma (m + 1) h1 h2
    exact ⟨h2, h3⟩

lemma iterated_three_wheel_eval_neg_tenth_alternating_W_prod_eq_neg_v_prod
    (Wn Wnp1 vn vnp1 : ℝ) (n : ℕ)
    (hvn : vn = (-1 : ℝ) ^ (n + 1) * Wn)
    (hvnp1 : vnp1 = (-1 : ℝ) ^ (n + 2) * Wnp1) :
    Wn * Wnp1 = - (vn * vnp1) := by
  have hpow : ((-1 : ℝ) ^ (n + 1)) * ((-1 : ℝ) ^ (n + 2)) = -1 := by
    have : n + 2 = (n + 1) + 1 := rfl
    rw [this, pow_succ]
    have hsq : ((-1 : ℝ) ^ (n + 1)) * ((-1 : ℝ) ^ (n + 1)) = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination -hsq
  have hprod : vn * vnp1 = - (Wn * Wnp1) := by
    rw [hvn, hvnp1]
    calc
      ((-1 : ℝ) ^ (n + 1) * Wn) * ((-1 : ℝ) ^ (n + 2) * Wnp1)
        = (((-1 : ℝ) ^ (n + 1)) * ((-1 : ℝ) ^ (n + 2))) * (Wn * Wnp1) := by ring
      _ = -1 * (Wn * Wnp1) := by rw [hpow]
      _ = - (Wn * Wnp1) := by ring
  linarith

/-- Strict sign alternation of consecutive iterated 3-wheel genus polynomials at -1/10. -/
theorem iterated_three_wheel_eval_neg_tenth_alternating (n : ℕ) (hn : 1 ≤ n) :
    Polynomial.eval (-1 / 10 : ℝ) (iterated_three_wheel_poly n) *
    Polynomial.eval (-1 / 10 : ℝ) (iterated_three_wheel_poly (n + 1)) < 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have h_ind := (iterated_three_wheel_eval_neg_tenth_alternating_v_val_ind m).1
  have hvn_pos : 0 < iterated_three_wheel_eval_neg_tenth_alternating_v_val (m + 1) := h_ind.1
  have hvnp1_pos : 0 < iterated_three_wheel_eval_neg_tenth_alternating_v_val (m + 1 + 1) := by linarith [h_ind.2]
  have hprod_pos : 0 < iterated_three_wheel_eval_neg_tenth_alternating_v_val (m + 1) *
                       iterated_three_wheel_eval_neg_tenth_alternating_v_val (m + 1 + 1) :=
    mul_pos hvn_pos hvnp1_pos
  have hrel := iterated_three_wheel_eval_neg_tenth_alternating_W_prod_eq_neg_v_prod
    (iterated_three_wheel_eval_neg_tenth_alternating_W_val (m + 1))
    (iterated_three_wheel_eval_neg_tenth_alternating_W_val (m + 1 + 1))
    (iterated_three_wheel_eval_neg_tenth_alternating_v_val (m + 1))
    (iterated_three_wheel_eval_neg_tenth_alternating_v_val (m + 1 + 1))
    (m + 1) rfl rfl
  dsimp [iterated_three_wheel_eval_neg_tenth_alternating_W_val] at hrel
  linarith
