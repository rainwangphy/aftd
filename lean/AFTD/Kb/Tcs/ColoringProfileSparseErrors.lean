import AFTD.Prelude

/-!
# coloring_profile_sparse_errors

Topic: information   Node: 1caac5475126

Provenance: helper lemma. OP-4255, intermediate alphabet cut law for coloring profiles, motivated by arXiv:2612.29650 §VI. Uses the deletion method of OP-3937.

For any θ>0 there is N≥32 such that q positive, q≤B, NB≤q², r>0 and Br exp(qr)≤2q imply r<1, 32Br≤θq, 8Br²/(1−r)^(2⌊q/4⌋+1)≤θ, (1−θ)exp(−qr)≤(1−r)^q and 32B exp(qr)≤θq².
-/

namespace AlphS

lemma growth {θ v : ℝ} (ht : 0 < θ) (hv : 0 ≤ v) (h : 4096 / θ ≤ v) :
    64 * (1 + v) ≤ θ * Real.exp (v/4) := by
  have h₀ : 4096 ≤ v*θ := (div_le_iff₀ ht).mp h
  have h₁ : (1+v)/8 ≤ Real.exp (v/8) := by
    linarith only [Real.add_one_le_exp (v/8)]
  calc
    _ ≤ θ * ((1+v)/8)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 4096 ≤ (1+v)*θ by linarith)
        (show 0 ≤ 1+v by linarith)]
    _ ≤ θ * Real.exp (v/8)^2 := by gcongr
    _ = _ := by rw [sq, ← Real.exp_add]; ring_nf

lemma scaled (θ : ℝ) (ht : 0 < θ) :
    ∃ N : ℕ, 32 ≤ N ∧ ∀ (q y v : ℝ), 0 < q → 0 ≤ y → 0 ≤ v →
      (N : ℝ)*y ≤ q*v → y*Real.exp v ≤ 2*q →
      32*y*(1+v)*Real.exp (3*v/4) ≤ θ*q := by
  let T := 4096 / θ
  have tp : 0 < T := by unfold T; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (32*T*(1+T)*Real.exp (3*T/4)/θ)
  refine ⟨max 32 n, le_max_left _ _, ?_⟩
  intro q y v hq hy hv hN he
  rcases le_total T v with h|h
  · calc
      _ = (y / 2 * Real.exp (3*v/4)) * (64*(1+v)) := by ring
      _ ≤ (y / 2 * Real.exp (3*v/4)) * (θ * Real.exp (v/4)) :=
        mul_le_mul_of_nonneg_left (growth ht hv h) (by positivity)
      _ = θ / 2 * (y * Real.exp v) := by
        rw [show Real.exp v = Real.exp (3*v/4) * Real.exp (v/4) by
          rw [← Real.exp_add]; ring_nf]
        ring
      _ ≤ θ / 2 * (2*q) := by gcongr
      _ = _ := by ring
  · have hN' : 0 < (↑(max 32 n) : ℝ) := by positivity
    have hn' : 32*T*(1+T)*Real.exp (3*T/4) ≤ (↑(max 32 n) : ℝ)*θ := by
      apply (div_le_iff₀ ht).mp
      exact le_trans hn.le (by exact_mod_cast le_max_right 32 n)
    apply le_of_mul_le_mul_left _ hN'
    calc
      _ = 32 * ((↑(max 32 n) : ℝ)*y) * (1+v) * Real.exp (3*v/4) := by ring
      _ ≤ 32 * (q*T) * (1+T) * Real.exp (3*T/4) := by
        have hy' : (↑(max 32 n) : ℝ)*y ≤ q*T := hN.trans (by gcongr)
        gcongr
      _ = q * (32*T*(1+T)*Real.exp (3*T/4)) := by ring
      _ ≤ q * ((↑(max 32 n) : ℝ)*θ) := by gcongr
      _ = _ := by ring

lemma power {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    1 - n*r^2 ≤ (1-r)^n * Real.exp (n*r) := by
  have h : 0 ≤ 1-r := by linarith
  have h₂ : -2 ≤ -(r^2) := by nlinarith
  have h₃ : 1 + -(r^2) ≤ (1-r) * Real.exp r := by
    nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp r) h]
  rw [Real.exp_nat_mul, ← mul_pow]
  calc
    _ = 1 + n * -(r^2) := by ring
    _ ≤ (1 + -(r^2)) ^ n := one_add_mul_le_pow h₂ n
    _ ≤ _ := pow_le_pow_left₀ (by nlinarith) h₃ n

lemma exp_scaled (θ : ℝ) (ht : 0 < θ) :
    ∃ M : ℕ, ∀ (Q B v : ℝ), 0 < B →
      (M : ℝ) * B ≤ Q → B*v*Real.exp v ≤ 2*Q →
      32*B*Real.exp v ≤ θ*Q := by
  let T := 64 / θ
  obtain ⟨M,hM⟩ := exists_nat_gt (32*Real.exp T/θ)
  refine ⟨M,?_⟩
  intro Q B v hB hMB hv
  rcases le_total T v with h|h
  · have h' : 64 ≤ v*θ := (div_le_iff₀ ht).mp h
    calc
      _ = (B/2 * Real.exp v) * 64 := by ring
      _ ≤ (B/2 * Real.exp v) * (v*θ) := mul_le_mul_of_nonneg_left h' (by positivity)
      _ = θ/2 * (B*v*Real.exp v) := by ring
      _ ≤ θ/2 * (2*Q) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := by ring
  · calc
      _ = (32*Real.exp v)*B := by ring
      _ ≤ (32*Real.exp T)*B := by gcongr
      _ ≤ ((M:ℝ)*θ)*B := mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp hM.le) hB.le
      _ = θ*((M:ℝ)*B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMB ht.le

end AlphS

theorem coloring_profile_sparse_errors (θ : ℝ) (ht : 0 < θ) :
    ∃ N : ℕ, 32 ≤ N ∧ ∀ (q : ℕ) (B r : ℝ), 0 < q → (q : ℝ) ≤ B →
      (N : ℝ) * B ≤ (q : ℝ)^2 → 0 < r → B*r*Real.exp (q*r) ≤ 2*(q : ℝ) →
      r < 1 ∧ 32*B*r ≤ θ*q ∧ (8*B*r^2 / (1-r)^(2*(q/4)+1) ≤ θ) ∧
      (1-θ)*Real.exp (-(q*r)) ≤ (1-r)^q ∧ 32*B*Real.exp (q*r) ≤ θ*(q:ℝ)^2 := by
  let τ := min θ (1/2)
  have tp : 0 < τ := lt_min ht (by norm_num)
  have tle : τ ≤ θ := min_le_left _ _
  have th : τ ≤ 1/2 := min_le_right _ _
  obtain ⟨N,hN,hscale⟩ := AlphS.scaled τ tp
  obtain ⟨M,hM⟩ := AlphS.exp_scaled θ ht
  refine ⟨max N M, le_trans hN (le_max_left _ _), ?_⟩
  intro q B r hq hB hmax hr hS
  have qp : 0 < (q : ℝ) := by exact_mod_cast hq
  have bp : 0 < B := lt_of_lt_of_le qp hB
  have hNB : (N:ℝ) * B ≤ (q:ℝ)^2 := le_trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left N M)) bp.le) hmax
  have hMB : (M:ℝ) * B ≤ (q:ℝ)^2 := le_trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right N M)) bp.le) hmax
  have hfinal := hM ((q:ℝ)^2) B (q*r) bp hMB
    (by nlinarith only [mul_le_mul_of_nonneg_right hS qp.le])
  have hq32 : 32 ≤ q := by
    have p : (32 : ℝ) ≤ N := by exact_mod_cast hN
    have b : (32 : ℝ) * q ≤ (N : ℝ) * B := by gcongr
    have c : (32 : ℝ) ≤ q := le_of_mul_le_mul_right (by nlinarith only [b,hNB]) qp
    exact_mod_cast c
  have h := hscale q (B*r) (q*r) qp (by positivity) (by positivity)
    (by nlinarith only [mul_le_mul_of_nonneg_right hNB hr.le]) hS
  let E := Real.exp (3*(q*r)/4)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hv : 0 ≤ (q : ℝ)*r := by positivity
  have h₁ : 32*B*r ≤ τ*q := by
    calc
      _ = 32*(B*r)*1*1 := by ring
      _ ≤ 32*(B*r)*(1+q*r)*E := by gcongr; linarith
      _ ≤ _ := h
  have h₂ : 32*B*r^2*E ≤ τ := by
    apply le_of_mul_le_mul_right _ qp
    calc
      _ = 32*(B*r)*(q*r)*E := by ring
      _ ≤ 32*(B*r)*(1+q*r)*E := by gcongr; linarith
      _ ≤ _ := h
  have h₃ : (q : ℝ)*r^2 ≤ τ := by
    calc
      _ ≤ B*r^2 := by gcongr
      _ ≤ 32*B*r^2*E := by
        calc
          _ = 1*B*r^2*1 := by ring
          _ ≤ _ := by gcongr; norm_num
      _ ≤ _ := h₂
  have hr1 : r < 1 := by
    apply lt_of_mul_lt_mul_left _ bp.le
    nlinarith only [h₁, mul_le_mul_of_nonneg_right th qp.le, hB, bp]
  refine ⟨hr1, h₁.trans (mul_le_mul_of_nonneg_right tle qp.le), ?_, ?_, hfinal⟩
  · let n := 2*(q/4)+1
    have hn : 4*(n : ℝ) ≤ 3*q := by
      have hn' : 4*n ≤ 3*q := by unfold n; omega
      exact_mod_cast hn'
    have he : Real.exp (n*r) ≤ E := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hn hr.le]
    have hnr : (n : ℝ)*r^2 ≤ τ :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith : (n : ℝ) ≤ q) (sq_nonneg r)) h₃
    have hpow : 1/2 ≤ (1-r)^n*E :=
      le_trans (by linarith : (1:ℝ)/2 ≤ 1 - n*r^2) ((AlphS.power hr hr1 n).trans
        (mul_le_mul_of_nonneg_left he (by positivity)))
    refine (div_le_iff₀ (show 0 < (1-r)^n by positivity)).mpr ?_
    apply le_of_mul_le_mul_right _ (show 0 < E from Real.exp_pos _)
    nlinarith only [mul_le_mul_of_nonneg_left hpow ht.le,h₂,tle,ht]
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact le_trans (by linarith : 1 - θ ≤ 1 - q*r^2) (AlphS.power hr hr1 q)
