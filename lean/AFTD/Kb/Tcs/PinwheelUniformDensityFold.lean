import AFTD.Prelude

/-!
# pinwheel_uniform_density_fold

Topic: algorithms   Node: a91583b3936d

Provenance: helper lemma. Density-fold route for OP-2742 and exact experiment 48466.

For real parameters satisfying the displayed positivity, threshold, density and rounding hypotheses, the folded residual density is at least H.
-/

theorem pinwheel_uniform_density_fold
    (H T A b F R : ℝ) (hH : 1 ≤ H) (hA : 0 ≤ A)
    (hcap : 0 < 1 - A + 1/b) (hthreshold : H + H/b ≤ T)
    (hD : T ≤ A + R) (hround : R ≤ (1 - A + 1/b) * F) : H ≤ F := by
  by_contra hn
  have hF : F < H := by linarith
  have hm := mul_pos hcap (show 0 < H-F by linarith)
  have hAterm := mul_nonneg hA (show 0 ≤ H-1 by linarith)
  have heq : A + (1-A+1/b)*H = H + H/b - A*(H-1) := by ring
  have hu : A + R < H + H/b := by
    calc
      _ < A + (1-A+1/b)*H := by nlinarith
      _ = H + H/b - A*(H-1) := heq
      _ ≤ H + H/b := by linarith
  linarith
