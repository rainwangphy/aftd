import AFTD.Prelude

/-!
# ceil_three_quarters_add_ceil_div_three_le

Topic: graphs   Node: cb1fe2ce7913

Provenance: helper lemma. arXiv:2612.39835, Proof of Corollary 1.3

For any non-negative integers d and n, the ceiling of (3/4)(d + ⌈n/3⌉) is at most the ceiling of (3(d+1) + n)/4.
-/

/-- Elementary ceiling inequality relating three-quarters of d plus ceil(n/3) to (3(d+1)+n)/4. -/
theorem ceil_three_quarters_add_ceil_div_three_le (d n : ℕ) :
    Nat.ceil ((3 : ℝ) / 4 * (d + Nat.ceil ((n : ℝ) / 3))) ≤
      Nat.ceil ((3 * (d + 1 : ℝ) + n) / 4) := by
  rw [Nat.ceil_le]
  set c : ℕ := Nat.ceil ((n : ℝ) / 3) with hcdef
  have hc0 : (0 : ℝ) ≤ (n : ℝ) / 3 := by positivity
  have hc : (c : ℝ) < (n : ℝ) / 3 + 1 := by
    simpa [hcdef] using Nat.ceil_lt_add_one hc0
  have hc_nat : 3 * c < n + 3 := by
    have : (3 * c : ℝ) < (n : ℝ) + 3 := by linarith
    exact_mod_cast this
  have hc_le : 3 * c ≤ n + 2 := by omega
  have hreal : ((3 * c : ℕ) : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hc_le
  have hA : (3 : ℝ) / 4 * (d + c) ≤ (3 * (d + 1 : ℝ) + n) / 4 := by
    have hd : (0 : ℝ) ≤ d := by positivity
    have : 3 * ((d : ℝ) + c) ≤ 3 * ((d : ℝ) + 1) + n := by linarith
    nlinarith
  calc
    (3 : ℝ) / 4 * (d + c) ≤ (3 * (d + 1 : ℝ) + n) / 4 := hA
    _ ≤ (Nat.ceil ((3 * (d + 1 : ℝ) + n) / 4) : ℝ) := Nat.le_ceil _
