import AFTD.Prelude

/-!
# cradle_upper_edge_spacing_weight

Topic: classical_mechanics   Node: b0bb682c39df

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

For real n>0, s≥3200, B≥16, g≥s, (nsB)²≤T≤32x, x≤4T, 4T−x≤1024 n²g², w>0, |w−z|≤(32/g)w, one has w≤2z, (z−w)² T≤32768 w² x/s² and (z−w)²(4T−x)≤(8192/(sB))² w² x.
-/

theorem cradle_upper_edge_spacing_weight {n s B T g x w z : ℝ}
    (pn : 0 < n) (ps : 3200 ≤ s) (pb : 16 ≤ B) (pg : s ≤ g)
    (pt : (n*s*B)^2 ≤ T) (high : T ≤ 32*x)
    (edge : x ≤ 4*T) (geo : 4*T-x ≤ 1024*n^2*g^2)
    (pw : 0 < w) (diff : |w-z| ≤ (32/g)*w) :
    w ≤ 2*z ∧ (z-w)^2*T ≤ (32768/s^2)*w^2*x ∧
    (z-w)^2*(4*T-x) ≤ (8192/(s*B))^2*w^2*x := by
  have hs : 0 < s := by linarith
  have hg : 0 < g := by linarith
  have hB : 0 < B := by linarith
  have hs2 : 0 < s^2 := by positivity
  have hg2 : 0 < g^2 := by positivity
  have hsB : 0 < s * B := by positivity
  have hsB2 : 0 < (s * B)^2 := by positivity
  have hT : 0 ≤ T := by
    have : 0 ≤ (n * s * B)^2 := by positivity
    linarith
  have hx : 0 ≤ x := by linarith

  -- Part 1: w ≤ 2*z
  have p1 : w ≤ 2 * z := by
    have h1 : w - z ≤ |w - z| := le_abs_self (w - z)
    have h2 : 32 / g ≤ 1 / 2 := by
      rw [div_le_iff₀ hg]
      linarith
    have h3 : (32 / g) * w ≤ (1 / 2) * w := by
      nlinarith
    linarith

  -- Bound on (z-w)^2 * g^2
  have h_sq : (z - w)^2 * g^2 ≤ 1024 * w^2 := by
    have h1 : |w - z| * g ≤ 32 * w := by
      have h : |w - z| * g ≤ ((32 / g) * w) * g := by nlinarith
      have h2 : ((32 / g) * w) * g = 32 * w := by
        calc ((32 / g) * w) * g = (32 / g * g) * w := by ring
        _ = 32 * w := by rw [div_mul_cancel₀ 32 (ne_of_gt hg)]
      linarith
    have h_nonneg : 0 ≤ |w - z| * g := by positivity
    have h_sq0 := mul_self_le_mul_self h_nonneg h1
    have h_id : (|w - z| * g) * (|w - z| * g) = (z - w)^2 * g^2 := by
      have : |w - z| * |w - z| = (z - w)^2 := by
        rw [← sq, sq_abs]
        ring
      calc (|w - z| * g) * (|w - z| * g) = (|w - z| * |w - z|) * g^2 := by ring
      _ = (z - w)^2 * g^2 := by rw [this]
    linarith

  -- Part 2: (z-w)^2*T ≤ (32768/s^2)*w^2*x
  have p2 : (z - w)^2 * T ≤ (32768 / s^2) * w^2 * x := by
    have hg2_ge : s^2 ≤ g^2 := by nlinarith
    have h_prod : (z - w)^2 * s^2 * T ≤ 1024 * w^2 * (32 * x) := by
      have h_zw_s2 : (z - w)^2 * s^2 ≤ 1024 * w^2 := by
        have : (z - w)^2 * s^2 ≤ (z - w)^2 * g^2 := by nlinarith
        linarith
      have : 0 ≤ 1024 * w^2 := by positivity
      nlinarith
    rw [show 32768 / s^2 * w^2 * x = (32768 * w^2 * x) / s^2 by ring]
    rw [le_div_iff₀ hs2]
    calc (z - w)^2 * T * s^2 = (z - w)^2 * s^2 * T := by ring
    _ ≤ 1024 * w^2 * (32 * x) := h_prod
    _ = 32768 * w^2 * x := by ring

  -- Part 3: (z-w)^2*(4*T-x) ≤ (8192/(s*B))^2*w^2*x
  have p3 : (z - w)^2 * (4 * T - x) ≤ (8192 / (s * B))^2 * w^2 * x := by
    have h_edge : 0 ≤ 4 * T - x := by linarith
    have h_nsB_le : n^2 * (s * B)^2 ≤ 32 * x := by
      calc n^2 * (s * B)^2 = (n * s * B)^2 := by ring
      _ ≤ T := pt
      _ ≤ 32 * x := high
    have h_step : ((z - w)^2 * g^2) * (4 * T - x) ≤ (1024 * w^2) * (1024 * n^2 * g^2) :=
      mul_le_mul h_sq geo h_edge (by positivity)
    have h_step2 : ((z - w)^2 * (4 * T - x) * (s * B)^2) * g^2 ≤ (8192^2 * w^2 * x) * g^2 := by
      calc ((z - w)^2 * (4 * T - x) * (s * B)^2) * g^2
        = ((z - w)^2 * g^2) * (4 * T - x) * (s * B)^2 := by ring
      _ ≤ (1024 * w^2) * (1024 * n^2 * g^2) * (s * B)^2 :=
        mul_le_mul_of_nonneg_right h_step (le_of_lt hsB2)
      _ = (1024 * 1024 * w^2 * g^2) * (n^2 * (s * B)^2) := by ring
      _ ≤ (1024 * 1024 * w^2 * g^2) * (32 * x) := by
        have : 0 ≤ 1024 * 1024 * w^2 * g^2 := by positivity
        nlinarith
      _ = 33554432 * (w^2 * g^2 * x) := by ring
      _ ≤ 67108864 * (w^2 * g^2 * x) := by
        have : 0 ≤ w^2 * g^2 * x := by positivity
        nlinarith
      _ = (8192^2 * w^2 * x) * g^2 := by ring
    have h_step3 : (z - w)^2 * (4 * T - x) * (s * B)^2 ≤ 8192^2 * w^2 * x :=
      (mul_le_mul_iff_of_pos_right hg2).mp h_step2
    rw [show (8192 / (s * B))^2 * w^2 * x = (8192^2 * w^2 * x) / (s * B)^2 by ring]
    rw [le_div_iff₀ hsB2]
    exact h_step3

  exact ⟨p1, p2, p3⟩
