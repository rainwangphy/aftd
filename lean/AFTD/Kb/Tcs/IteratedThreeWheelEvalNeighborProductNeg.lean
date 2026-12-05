import AFTD.Prelude
import AFTD.Kb.Tcs.IteratedThreeWheelPoly
import AFTD.Kb.Tcs.IteratedThreeWheelRecurrenceSlackPos
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# iterated_three_wheel_eval_neighbor_product_neg

Topic: combinatorics   Node: b4e1b366fe6d

Provenance: formalization of a published result. Source: arXiv:2612.06072, Lemma 2.2 and Eq. (4)

For any integer $n \ge 2$ and any negative root $s < 0$ of the iterated 3-wheel genus polynomial $W_n$, the product of the neighboring polynomials evaluated at $s$, $W_{n-1}(s) W_{n+1}(s)$, is strictly negative.
-/

lemma eval_iterated_three_wheel_poly_add_three (n : ℕ) (s : ℝ) :
    Polynomial.eval s (iterated_three_wheel_poly (n + 3)) =
      (1 + 144 * s) * Polynomial.eval s (iterated_three_wheel_poly (n + 2)) +
      54 * s * (2 - 29 * s + 306 * s ^ 2) * Polynomial.eval s (iterated_three_wheel_poly (n + 1)) -
      5832 * s ^ 3 * (1 - 11 * s) * Polynomial.eval s (iterated_three_wheel_poly n) := by
  change Polynomial.eval s (iterated_three_wheel_poly (n + 1 + 1 + 1)) = _
  rw [iterated_three_wheel_poly]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]

lemma eval_iterated_three_wheel_poly_zero (s : ℝ) :
    Polynomial.eval s (iterated_three_wheel_poly 0) = 1 / 27 := by
  change Polynomial.eval s (Polynomial.C (1 / 27 : ℝ)) = 1 / 27
  simp

lemma eval_iterated_three_wheel_poly_one (s : ℝ) :
    Polynomial.eval s (iterated_three_wheel_poly 1) = 1 + 7 * s := by
  change Polynomial.eval s (1 + 7 * Polynomial.X) = 1 + 7 * s
  simp

lemma eval_iterated_three_wheel_poly_two (s : ℝ) :
    Polynomial.eval s (iterated_three_wheel_poly 2) = 1 + 139 * s + 1120 * s ^ 2 + 468 * s ^ 3 := by
  change Polynomial.eval s (1 + 139 * Polynomial.X + 1120 * Polynomial.X ^ 2 + 468 * Polynomial.X ^ 3) = _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]

lemma u_recurrence_base (s W0 W1 W2 W3 : ℝ) (hs : s ≠ 0)
    (hW3 : W3 = (1 + 144 * s) * W2 + 54 * s * (2 - 29 * s + 306 * s ^ 2) * W1 - 5832 * s ^ 3 * (1 - 11 * s) * W0) :
    9 * (2 - 29 * s + 306 * s ^ 2) * (W1 / (-6 * s)) =
      (1 + 144 * s) * (W2 / (-6 * s) ^ 2) + 6 * s * (W3 / (-6 * s) ^ 3) + (-162 * s * (1 - 11 * s)) * W0 := by
  have _hpos : -6 * s ≠ 0 := mul_ne_zero (by norm_num) hs
  subst hW3
  field_simp
  ring

lemma u_recurrence_step (s : ℝ) (hs : s ≠ 0) (k : ℕ)
    (W0 W1 W2 W3 : ℝ)
    (hW3 : W3 = (1 + 144 * s) * W2 + 54 * s * (2 - 29 * s + 306 * s ^ 2) * W1 - 5832 * s ^ 3 * (1 - 11 * s) * W0) :
    9 * (2 - 29 * s + 306 * s ^ 2) * (W1 / (-6 * s) ^ (k + 1)) =
      (1 + 144 * s) * (W2 / (-6 * s) ^ (k + 2)) +
      6 * s * (W3 / (-6 * s) ^ (k + 3)) +
      (-162 * s * (1 - 11 * s)) * (W0 / (-6 * s) ^ k) := by
  have hbase := u_recurrence_base s W0 W1 W2 W3 hs hW3
  have hpow1 : (-6 * s) ^ (k + 1) = (-6 * s) ^ k * (-6 * s) := by ring
  have hpow2 : (-6 * s) ^ (k + 2) = (-6 * s) ^ k * (-6 * s) ^ 2 := by ring
  have hpow3 : (-6 * s) ^ (k + 3) = (-6 * s) ^ k * (-6 * s) ^ 3 := by ring
  rw [hpow1, hpow2, hpow3]
  have hdiv (A B : ℝ) : A / ((-6 * s) ^ k * B) = (A / B) / (-6 * s) ^ k := by
    rw [mul_comm, ← div_div]
  rw [hdiv W1 (-6 * s), hdiv W2 ((-6 * s) ^ 2), hdiv W3 ((-6 * s) ^ 3)]
  have : 9 * (2 - 29 * s + 306 * s ^ 2) * ((W1 / (-6 * s)) / (-6 * s) ^ k) =
      (9 * (2 - 29 * s + 306 * s ^ 2) * (W1 / (-6 * s))) / (-6 * s) ^ k := by ring
  rw [this, hbase]
  ring

lemma b_slack_ineq (s : ℝ) (hs : s < 0) :
    let b : ℝ := 9 * (2 - 29 * s + 306 * s ^ 2)
    let c : ℝ := -162 * s * (1 - 11 * s)
    |1 + 144 * s| - 6 * s + c < b := by
  intro b c
  have _hslack := iterated_three_wheel_recurrence_slack_pos s
  have _habs : |1 + 144 * s| ≤ 1 - 144 * s := by
    rw [abs_le]
    constructor <;> linarith
  have _hdiff : b - (1 - 144 * s - 6 * s + c) = 17 + 51 * s + 972 * s ^ 2 := by
    dsimp [b, c]; ring
  linarith

lemma c_lt_b (s : ℝ) (hs : s < 0) :
    let b : ℝ := 9 * (2 - 29 * s + 306 * s ^ 2)
    let c : ℝ := -162 * s * (1 - 11 * s)
    0 < c ∧ c < b := by
  intro b c
  have hpos : 0 < c := by
    dsimp [c]; nlinarith
  have hslack := b_slack_ineq s hs
  have _habs : 0 ≤ |1 + 144 * s| := abs_nonneg _
  have : c < b := by linarith
  exact ⟨hpos, this⟩

lemma u0_lt_max_u1_u2 (s : ℝ) (_hs : s < 0) :
    (1 : ℝ) / 27 < |(1 + 7 * s) / (-6 * s)| ∨
    (1 : ℝ) / 27 < |(1 + 139 * s + 1120 * s ^ 2 + 468 * s ^ 3) / (36 * s ^ 2)| := by
  by_cases h1 : s < -9/61
  · left
    have hs_neg : 0 < -6 * s := by linarith
    have h_lt : (1 + 7 * s) / (-6 * s) < -(1 / 27) := by
      rw [div_lt_iff₀ hs_neg]
      linarith
    have : 1 / 27 < |(1 + 7 * s) / (-6 * s)| := by
      rw [abs_of_neg (by linarith [h_lt])]
      linarith
    exact this
  · have _h1 : -9/61 ≤ s := by linarith
    by_cases h2 : -9/65 < s
    · left
      have hs_neg : 0 < -6 * s := by linarith
      have h_gt : 1 / 27 < (1 + 7 * s) / (-6 * s) := by
        rw [lt_div_iff₀ hs_neg]
        linarith
      have : 1 / 27 < |(1 + 7 * s) / (-6 * s)| := by
        rw [abs_of_pos (by linarith [h_gt])]
        linarith
      exact this
    · have _h2 : s ≤ -9/65 := by linarith
      right
      have hs1 : 0 < 36 * s ^ 2 := by nlinarith
      have h_gt : (1 : ℝ) / 27 < (1 + 139 * s + 1120 * s ^ 2 + 468 * s ^ 3) / (36 * s ^ 2) := by
        rw [div_lt_div_iff₀ (by norm_num) hs1]
        nlinarith
      have : (1 : ℝ) / 27 < |(1 + 139 * s + 1120 * s ^ 2 + 468 * s ^ 3) / (36 * s ^ 2)| := by
        rw [abs_of_pos (by linarith [h_gt])]
        exact h_gt
      exact this

lemma quad_ineq_neg (b c uA uB : ℝ) (hc : 0 ≤ c) (hcb : c < b) (hlt : |uA| < |uB|) (hpos : 0 < |uB|) :
    c * uB * uA - b * uB ^ 2 < 0 := by
  have _h1 : c * uB * uA ≤ c * |uB| * |uA| := by
    have : c * uB * uA ≤ |c * uB * uA| := le_abs_self _
    have _h2 : |c * uB * uA| = c * |uB| * |uA| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hc]
    linarith
  have _h2 : c * |uB| * |uA| < b * uB ^ 2 := by
    have h3 : c * |uA| < b * |uB| := by nlinarith
    have _h4 : |uB| * (c * |uA|) < |uB| * (b * |uB|) := mul_lt_mul_of_pos_left h3 hpos
    have _h5 : |uB| * (b * |uB|) = b * uB ^ 2 := by
      have : |uB| * |uB| = uB ^ 2 := by rw [← sq, sq_abs]
      linear_combination b * this
    have _h6 : c * |uB| * |uA| = |uB| * (c * |uA|) := by ring
    linarith
  linarith

lemma max_index_eq (n : ℕ) (_hn : 2 ≤ n) (f : ℕ → ℝ) (u : ℕ → ℝ)
    (hfu : ∀ k, f k = |u k|)
    (b c : ℝ) (s : ℝ) (_hs : s < 0) (hc : 0 ≤ c) (hb : 0 < b)
    (hslack : |1 + 144 * s| - 6 * s + c < b)
    (hrec : ∀ k, k + 3 ≤ n → b * u (k + 1) = (1 + 144 * s) * u (k + 2) + 6 * s * u (k + 3) + c * u k)
    (j : ℕ) (hmax : ∀ x ∈ Finset.range (n + 1), f x ≤ f j)
    (_h1 : 1 ≤ j) (_hj_le : j ≤ n - 2) (hfj_pos : 0 < f j) : False := by
  have hk : j - 1 + 3 ≤ n := by omega
  have hrec_j := hrec (j - 1) hk
  have hj_sub : j - 1 + 1 = j := by omega
  have hj_add1 : j - 1 + 2 = j + 1 := by omega
  have hj_add2 : j - 1 + 3 = j + 2 := by omega
  rw [hj_sub, hj_add1, hj_add2] at hrec_j
  have hjm1_mem : j - 1 ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
  have hjp1_mem : j + 1 ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
  have hjp2_mem : j + 2 ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
  have hle_m1 : |u (j - 1)| ≤ f j := hfu (j - 1) ▸ hmax _ hjm1_mem
  have hle_p1 : |u (j + 1)| ≤ f j := hfu (j + 1) ▸ hmax _ hjp1_mem
  have hle_p2 : |u (j + 2)| ≤ f j := hfu (j + 2) ▸ hmax _ hjp2_mem
  have htri : |b * u j| ≤ |(1 + 144 * s) * u (j + 1)| + |6 * s * u (j + 2)| + |c * u (j - 1)| := by
    rw [hrec_j]
    have : ∀ x y z : ℝ, |x + y + z| ≤ |x| + |y| + |z| := by
      intros x y z; have := abs_add_le (x + y) z; have := abs_add_le x y; linarith
    exact this _ _ _
  have h1_le : |(1 + 144 * s) * u (j + 1)| ≤ |1 + 144 * s| * f j := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hle_p1 (abs_nonneg _)
  have h2_le : |6 * s * u (j + 2)| ≤ (-6 * s) * f j := by
    rw [abs_mul]
    have : |6 * s| = -6 * s := by rw [abs_of_neg (by linarith : 6 * s < 0)]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hle_p2 (by linarith)
  have h3_le : |c * u (j - 1)| ≤ c * f j := by
    rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left hle_m1 hc
  have htot : |b * u j| ≤ (|1 + 144 * s| - 6 * s + c) * f j := by
    calc |b * u j| ≤ |(1 + 144 * s) * u (j + 1)| + |6 * s * u (j + 2)| + |c * u (j - 1)| := htri
    _ ≤ |1 + 144 * s| * f j + (-6 * s) * f j + c * f j := by linarith
    _ = (|1 + 144 * s| - 6 * s + c) * f j := by ring
  have hbj : |b * u j| = b * f j := by rw [abs_mul, abs_of_pos hb, ← hfu]
  rw [hbj] at htot
  have : b * f j < b * f j := by
    calc b * f j ≤ (|1 + 144 * s| - 6 * s + c) * f j := htot
    _ < b * f j := mul_lt_mul_of_pos_right hslack hfj_pos
  exact lt_irrefl _ this

lemma u_max_facts (n : ℕ) (hn : 2 ≤ n) (f : ℕ → ℝ) (u : ℕ → ℝ)
    (hfu : ∀ k, f k = |u k|)
    (b c : ℝ) (s : ℝ) (hs : s < 0) (hc : 0 ≤ c) (hb : 0 < b)
    (hslack : |1 + 144 * s| - 6 * s + c < b)
    (hrec : ∀ k, k + 3 ≤ n → b * u (k + 1) = (1 + 144 * s) * u (k + 2) + 6 * s * u (k + 3) + c * u k)
    (hu0_lt : f 0 < f 1 ∨ f 0 < f 2)
    (hun : u n = 0)
    (j : ℕ) (hj : j ∈ Finset.range (n + 1)) (hmax : ∀ x ∈ Finset.range (n + 1), f x ≤ f j) :
    |u (n - 2)| < |u (n - 1)| ∧ 0 < |u (n - 1)| := by
  have h1_mem : 1 ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
  have h2_mem : 2 ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
  have h0_lt_fj : f 0 < f j := by
    rcases hu0_lt with h | h
    · exact lt_of_lt_of_le h (hmax 1 h1_mem)
    · exact lt_of_lt_of_le h (hmax 2 h2_mem)
  have hfj_pos : 0 < f j := by
    have : 0 ≤ f 0 := by rw [hfu]; exact abs_nonneg _
    linarith
  have _hj_ne_0 : j ≠ 0 := by
    intro hj_eq_0
    rw [hj_eq_0] at h0_lt_fj
    exact lt_irrefl _ h0_lt_fj
  have _hj_ne_n : j ≠ n := by
    intro hj_eq_n
    have hfn : f n = 0 := by rw [hfu, hun, abs_zero]
    have : f j = 0 := by rw [hj_eq_n, hfn]
    linarith
  have _hj_lt_n : j < n := by
    have : j < n + 1 := Finset.mem_range.mp hj
    omega
  have hj_eq_nm1 : j = n - 1 := by
    by_contra _h_contra
    have hj_le_nm2 : j ≤ n - 2 := by omega
    have hj_ge_1 : 1 ≤ j := by omega
    exact max_index_eq n hn f u hfu b c s hs hc hb hslack hrec j hmax hj_ge_1 hj_le_nm2 hfj_pos
  have hfnm1_pos : 0 < |u (n - 1)| := by
    rw [← hfu, ← hj_eq_nm1]
    exact hfj_pos
  have hlt_nm2 : |u (n - 2)| < |u (n - 1)| := by
    rw [← hfu, ← hfu, ← hj_eq_nm1]
    have hle : f (n - 2) ≤ f j := hmax (n - 2) (by rw [Finset.mem_range]; omega)
    cases lt_or_eq_of_le hle with
    | inl hlt => exact hlt
    | inr heq =>
      exfalso
      have hmax_nm2 : ∀ x ∈ Finset.range (n + 1), f x ≤ f (n - 2) := by
        intro x hx; rw [heq]; exact hmax x hx
      by_cases _hn2 : n = 2
      · have : (2 : ℕ) - 2 = 0 := rfl
        have h_nm2_zero : n - 2 = 0 := by omega
        rw [h_nm2_zero] at heq
        linarith
      · have _hn_ge_3 : 3 ≤ n := by omega
        have h1 : 1 ≤ n - 2 := by omega
        have h2 : n - 2 ≤ n - 2 := le_rfl
        have hpos : 0 < f (n - 2) := by rw [heq]; exact hfj_pos
        exact max_index_eq n hn f u hfu b c s hs hc hb hslack hrec (n - 2) hmax_nm2 h1 h2 hpos
  exact ⟨hlt_nm2, hfnm1_pos⟩

lemma W_neighbor_prod_k (s : ℝ) (k : ℕ)
    (Wprev2 Wprev1 Wnext : ℝ) (uprev2 uprev1 : ℝ)
    (hWprev2 : Wprev2 = uprev2 * (-6 * s) ^ k)
    (hWprev1 : Wprev1 = uprev1 * (-6 * s) ^ (k + 1))
    (hWnext : Wnext = 54 * s * (2 - 29 * s + 306 * s ^ 2) * Wprev1 + (-5832 * s ^ 3 * (1 - 11 * s)) * Wprev2) :
    let b : ℝ := 9 * (2 - 29 * s + 306 * s ^ 2)
    let c : ℝ := -162 * s * (1 - 11 * s)
    Wprev1 * Wnext = (-6 * s) ^ (2 * k + 3) * (c * uprev1 * uprev2 - b * uprev1 ^ 2) := by
  intro b c
  subst hWprev2 hWprev1 hWnext
  have hpow2 : (-6 * s) ^ (k + 2) = (-6 * s) ^ (k + 1) * (-6 * s) := by ring
  have hpow3 : (-6 * s) ^ (2 * k + 3) = (-6 * s) ^ (k + 1) * (-6 * s) ^ (k + 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hc1 : 54 * s * (2 - 29 * s + 306 * s ^ 2) = -(-6 * s) * b := by dsimp [b]; ring
  have hc2 : -5832 * s ^ 3 * (1 - 11 * s) = (-6 * s) ^ 2 * c := by dsimp [c]; ring
  rw [hc1, hc2, hpow3]
  have hpow_k2 : (-6 * s) ^ (k + 2) = (-6 * s) ^ k * (-6 * s) ^ 2 := by ring
  linear_combination
    uprev1 * (-6 * s) ^ (k + 1) * (-b * uprev1) * hpow2 +
    uprev1 * (-6 * s) ^ (k + 1) * (c * uprev2) * hpow_k2

/-- At any negative zero of W_n, the product W_{n-1}(s) * W_{n+1}(s) is strictly negative. -/
theorem iterated_three_wheel_eval_neighbor_product_neg (n : ℕ) (s : ℝ) (hn : 2 ≤ n) (hs : s < 0)
    (hzero : Polynomial.eval s (iterated_three_wheel_poly n) = 0) :
    Polynomial.eval s (iterated_three_wheel_poly (n - 1)) * Polynomial.eval s (iterated_three_wheel_poly (n + 1)) < 0 := by
  let W : ℕ → ℝ := fun m => Polynomial.eval s (iterated_three_wheel_poly m)
  let u : ℕ → ℝ := fun m => W m / (-6 * s) ^ m
  let f : ℕ → ℝ := fun m => |u m|
  let b : ℝ := 9 * (2 - 29 * s + 306 * s ^ 2)
  let c : ℝ := -162 * s * (1 - 11 * s)
  have hs_ne : s ≠ 0 := ne_of_lt hs
  have hb_pos : 0 < b := by dsimp [b]; nlinarith
  have hc_pos : 0 < c := (c_lt_b s hs).1
  have hc_nonneg : 0 ≤ c := le_of_lt hc_pos
  have hc_lt_b : c < b := (c_lt_b s hs).2
  have hslack := b_slack_ineq s hs
  have hun : u n = 0 := by
    dsimp [u, W]
    rw [hzero, zero_div]
  have hfu : ∀ k, f k = |u k| := fun _ => rfl
  have hu0 : u 0 = 1 / 27 := by
    dsimp [u, W]
    rw [eval_iterated_three_wheel_poly_zero, pow_zero, div_one]
  have hu1 : u 1 = (1 + 7 * s) / (-6 * s) := by
    dsimp [u, W]
    rw [eval_iterated_three_wheel_poly_one, pow_one]
  have hu2 : u 2 = (1 + 139 * s + 1120 * s ^ 2 + 468 * s ^ 3) / (36 * s ^ 2) := by
    dsimp [u, W]
    rw [eval_iterated_three_wheel_poly_two]
    have : (-6 * s) ^ 2 = 36 * s ^ 2 := by ring
    rw [this]
  have hu0_lt : f 0 < f 1 ∨ f 0 < f 2 := by
    dsimp [f]
    rw [hu0, hu1, hu2, abs_of_pos (by norm_num)]
    exact u0_lt_max_u1_u2 s hs
  have hrec : ∀ k, k + 3 ≤ n → b * u (k + 1) = (1 + 144 * s) * u (k + 2) + 6 * s * u (k + 3) + c * u k := by
    intro k _hk
    have hW3 := eval_iterated_three_wheel_poly_add_three k s
    exact u_recurrence_step s hs_ne k (W k) (W (k + 1)) (W (k + 2)) (W (k + 3)) hW3
  have hnonempty : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1)) f hnonempty
  have ⟨hlt, hpos⟩ := u_max_facts n hn f u hfu b c s hs hc_nonneg hb_pos hslack hrec hu0_lt hun j hj hmax
  have hquad := quad_ineq_neg b c (u (n - 2)) (u (n - 1)) hc_nonneg hc_lt_b hlt hpos
  let k := n - 2
  have hWprev2 : W (n - 2) = u (n - 2) * (-6 * s) ^ k := by
    dsimp [u, k]
    have hne : (-6 * s) ^ (n - 2) ≠ 0 := pow_ne_zero _ (by linarith)
    rw [div_mul_cancel₀ _ hne]
  have hWprev1 : W (n - 1) = u (n - 1) * (-6 * s) ^ (k + 1) := by
    dsimp [u, k]
    have h_eq : n - 1 = n - 2 + 1 := by omega
    rw [h_eq]
    have hne : (-6 * s) ^ (n - 2 + 1) ≠ 0 := pow_ne_zero _ (by linarith)
    rw [div_mul_cancel₀ _ hne]
  have hWrec := eval_iterated_three_wheel_poly_add_three k s
  have hk_add3 : k + 3 = n + 1 := by omega
  have hk_add2 : k + 2 = n := by omega
  have hk_add1 : k + 1 = n - 1 := by omega
  rw [hk_add3, hk_add2, hk_add1] at hWrec
  rw [hzero, mul_zero, zero_add] at hWrec
  have hWnext : W (n + 1) = 54 * s * (2 - 29 * s + 306 * s ^ 2) * W (n - 1) + (-5832 * s ^ 3 * (1 - 11 * s)) * W (n - 2) := by
    linear_combination hWrec
  have hprod := W_neighbor_prod_k s k (W (n - 2)) (W (n - 1)) (W (n + 1)) (u (n - 2)) (u (n - 1)) hWprev2 hWprev1 hWnext
  have hpow_pos : 0 < (-6 * s) ^ (2 * k + 3) := by
    have : 0 < -6 * s := by linarith
    positivity
  have hfinal : W (n - 1) * W (n + 1) < 0 := by
    rw [hprod]
    exact mul_neg_of_pos_of_neg hpow_pos hquad
  exact hfinal
