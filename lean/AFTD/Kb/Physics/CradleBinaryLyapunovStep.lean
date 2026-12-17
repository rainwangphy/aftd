import AFTD.Prelude

/-!
# cradle_binary_lyapunov_step

Topic: classical_mechanics   Node: 6797e3c0cdb4

Provenance: helper lemma. step towards cradle_binary_parity_rounding

If real values c, d satisfy c² + d² ≤ (10¹²)² and increments Δ₁, Δ₂ satisfy |Δ₁|, |Δ₂| ≤ 2·10⁷ and the drift condition c Δ₁ + d Δ₂ ≤ −(10⁷/2000)(|c| + |d|), then (c + Δ₁)² + (d + Δ₂)² ≤ (10¹²)².
-/

open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 3600

/-- Algebraic Lyapunov step: negative inner product drift dominates bounded increments when the error sums are large, keeping the sum of squares bounded by (10^12)^2. -/
theorem cradle_binary_lyapunov_step (c d Δ1 Δ2 : ℝ)
    (hΔ1 : |Δ1| ≤ 2 * 10^7) (hΔ2 : |Δ2| ≤ 2 * 10^7)
    (hdot : c * Δ1 + d * Δ2 ≤ - ((10^7 : ℝ) / 2000) * (|c| + |d|))
    (hbound : c^2 + d^2 ≤ (10^12 : ℝ)^2) :
    (c + Δ1)^2 + (d + Δ2)^2 ≤ (10^12 : ℝ)^2 := by
  have s := sq_le_sq.mpr (hΔ1.trans (le_abs_self _))
  have t := sq_le_sq.mpr (hΔ2.trans (le_abs_self _))
  by_cases big : (10:ℝ)^11 ≤ |c|+|d|
  · linarith only [s,t,hdot,hbound,big]
  have cc : |c| ≤ (10:ℝ)^11 := by linarith only [big,abs_nonneg d]
  have dd : |d| ≤ (10:ℝ)^11 := by linarith only [big,abs_nonneg c]
  have a := sq_le_sq.mpr (cc.trans (le_abs_self _))
  have b := sq_le_sq.mpr (dd.trans (le_abs_self _))
  linarith only [s,t,hdot,a,b,abs_nonneg c,abs_nonneg d]
