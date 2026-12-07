import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2CompressionOpNormLe
import AFTD.Kb.Tcs.Ks2LiftDistinctOuters
import AFTD.Kb.Tcs.Ks2TightDiagonalContraction

/-!
# ks2_rotation_uniform_loss

Topic: np_completeness   Node: 31f6532ecbe3

Provenance: helper lemma. Original two-copy rotation reduction for OP-2182, arXiv:2611.27740, Section 4. The proof uses the precise scaled-rational frame encoding.

For any tight finite complex frame and labels at least K with K at least 3, any independently signed rational rotated pairs in double dimension have discrepancy at least the discrepancy of the signing selecting the first sign of every pair minus 8/K². Compress to the first block and factor the signed error through a diagonal contraction.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
theorem ks2_compression_signed_formula {n d : ℕ} (k : Fin n → ℕ) (v : Fin n → Fin d → ℂ)
    (s u : Fin n → ℝ) :
    (∑ i, (((s i : ℂ) • ks2_vouter (ks2_rotated (k i) false (v i))) +
      (u i : ℂ) • ks2_vouter (ks2_rotated (k i) true (v i)))).toBlocks₁₁ =
    (∑ i, (s i : ℂ) • ks2_vouter (v i)) +
      ∑ i, (((u i - s i : ℝ) * (ks2_rotation_sin (k i) : ℝ)^2 : ℝ) : ℂ) • ks2_vouter (v i) := by
  ext a b
  have hh (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ) : M.toBlocks₁₁ a b = M (Sum.inl a) (Sum.inl b) := rfl
  rw [hh]
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ks2_rotated,
    ks2_lift_coords_outer, Matrix.fromBlocks_apply₁₁, ks2_rotation_x, ks2_rotation_y,
    Bool.false_eq_true, if_true, if_false, Rat.cast_neg, neg_sq, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h : (ks2_rotation_cos (k i) : ℂ)^2 + (ks2_rotation_sin (k i) : ℂ)^2 = 1 := by
    exact_mod_cast ks2_rotation_unit (k i)
  push_cast
  linear_combination (s i : ℂ) * (ks2_vouter (v i) a b) * h

def ks2_sign (b : Bool) : ℝ := if b then 1 else -1

theorem ks2_rotation_uniform_loss {n d K : ℕ} (hK : 3 ≤ K) (k : Fin n → ℕ)
    (hk : ∀ i, K ≤ k i) (v : Fin n → Fin d → ℂ) (ht : ∑ i, ks2_vouter (v i) = 1)
    (s u : Fin n → Bool) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d)
      (∑ i, ((ks2_sign (s i) : ℝ) : ℂ) • ks2_vouter (v i))‖ ≤
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d ⊕ Fin d)
      (∑ i, (((ks2_sign (s i) : ℝ) : ℂ) • ks2_vouter (ks2_rotated (k i) false (v i)) +
        ((ks2_sign (u i) : ℝ) : ℂ) • ks2_vouter (ks2_rotated (k i) true (v i))))‖ +
      8 / (K:ℝ)^2 := by
  let S := ∑ i, ((ks2_sign (s i) : ℝ) : ℂ) • ks2_vouter (v i)
  let e := fun i => (((ks2_sign (u i) - ks2_sign (s i)) *
    (ks2_rotation_sin (k i) : ℝ)^2 : ℝ) : ℂ)
  let M := ∑ i, (((ks2_sign (s i) : ℝ) : ℂ) • ks2_vouter (ks2_rotated (k i) false (v i)) +
        ((ks2_sign (u i) : ℝ) : ℂ) • ks2_vouter (ks2_rotated (k i) true (v i)))
  have hm : M.toBlocks₁₁ = S + ∑ i, e i • ks2_vouter (v i) :=
    ks2_compression_signed_formula k v (fun i => ks2_sign (s i)) (fun i => ks2_sign (u i))
  have he (i : Fin n) : ‖e i‖ ≤ 8 / (K:ℝ)^2 := by
    have h1 : (0:ℝ) ≤ ks2_rotation_sin (k i) := by
      exact_mod_cast (ks2_rotation_sin_range _ (hK.trans (hk i))).1.le
    have h2 : (ks2_rotation_sin (k i) : ℝ) ≤ 2/(k i:ℝ) := by
      have hq : (ks2_rotation_sin (k i) : ℝ) ≤ (((2:ℚ)/(k i : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast (ks2_rotation_sin_range _ (hK.trans (hk i))).2.2
      simpa using hq
    have hK' : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have h3 : (ks2_rotation_sin (k i) : ℝ) ≤ 2/(K:ℝ) := h2.trans
      (div_le_div_of_nonneg_left (by norm_num) hK' (by exact_mod_cast hk i))
    have h4 : |ks2_sign (u i) - ks2_sign (s i)| ≤ 2 := by
      cases s i <;> cases u i <;> norm_num [ks2_sign]
    dsimp only [e]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (ks2_rotation_sin (k i):ℝ))]
    calc
      _ ≤ 2 * (2 / (K:ℝ))^2 := by gcongr
      _ = _ := by ring
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d)
  have hs : S = M.toBlocks₁₁ - ∑ i, e i • ks2_vouter (v i) := by rw [hm, add_sub_cancel_right]
  change ‖T S‖ ≤ _ + _
  calc
    _ = ‖T M.toBlocks₁₁ - T (∑ i, e i • ks2_vouter (v i))‖ := by rw [hs, map_sub]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (ks2_compression_op_norm_le M)
      (ks2_tight_diagonal_contraction v ht e _ (by positivity) he))
