import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2MonochromaticBucketFloor
import AFTD.Kb.Tcs.Ks2PaperGapParameters

/-!
# ks2_no_three_coloring_column_gap

Topic: np_completeness   Node: ac4cc4cdbbf6

Provenance: helper lemma. arXiv:2611.27740, Section 3, Lemmas 3.3–3.5. Hypergraph rounding, sparse column identities and flat orthogonal blocks in the repeated-frame soundness proof.

For every uniform r at least four, a hypergraph with no proper three-coloring and any complex matrix whose edge column energies satisfy the exact discrepancy-block formula have spectral norm at least the published gap beta_r. Round the vertex averages into three buckets and test one monochromatic edge column.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
theorem ks2_column_energy_bound {D : Type*} [Fintype D] [DecidableEq D] (M : Matrix D D ℂ) (j : D) :
    (∑ i, ‖M i j‖^2) ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := D) M‖^2 := by
  let e : EuclideanSpace ℂ D := EuclideanSpace.single j 1
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := D) M
  have he : ‖e‖ = 1 := by simp [e]
  have hm (i : D) : (T e) i = M i j := by
    change (∑ k, M i k * (EuclideanSpace.single j (1:ℂ)) k) = M i j
    simp [EuclideanSpace.single_apply, mul_ite]
  calc
    _ = ‖T e‖^2 := by rw [EuclideanSpace.norm_sq_eq]; simp_rw [hm]
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (by simpa only [he,mul_one] using T.le_opNorm e) 2

theorem ks2_no_three_coloring_column_gap {V D E : Type*} [Fintype D] [DecidableEq D]
    (r : ℕ) (hr : 4 ≤ r) (edge : E → Finset V) (coord : E → D) (hc : ∀ e, (edge e).card = r)
    (hbad : ∀ f : V → Fin 3, ∃ e a, ∀ v ∈ edge e, f v = a)
    (y : V → ℝ) (aux : E → ℝ) (haux : ∀ e, |aux e| ≤ 2)
    (Z : Matrix D D ℂ)
    (hlocal : ∀ e, (∑ i, ‖Z i (coord e)‖^2) =
      (ks2_paper_alpha r : ℝ)^2 *
        (((∑ v ∈ edge e,y v) + aux e)^2 + (r:ℝ) - ∑ v ∈ edge e,(y v)^2)) :
    ks2_paper_beta r ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := D) Z‖ := by
  let k := 2/((r:ℝ)-1)
  let f := fun v => if y v < -k then (0 : Fin 3) else if k < y v then 2 else 1
  obtain ⟨e,a,he⟩ := hbad f
  have hcase : (∀ v ∈ edge e, |y v| ≤ k) ∨ (∀ v ∈ edge e,k ≤ y v) ∨ (∀ v ∈ edge e,y v ≤ -k) := by
    fin_cases a
    · right; right; intro v hv
      have hh := he v hv
      dsimp [f] at hh
      split_ifs at hh <;> first | (exfalso; exact (by decide : (2:Fin 3) ≠ 0) hh) |
        (exfalso; exact (by decide : (1:Fin 3) ≠ 0) hh) | linarith
    · left; intro v hv
      have hh := he v hv
      dsimp [f] at hh
      split_ifs at hh <;> first | (exfalso; exact (by decide : (0:Fin 3) ≠ 1) hh) |
        (exfalso; exact (by decide : (2:Fin 3) ≠ 1) hh) | (apply abs_le.mpr; constructor <;> linarith)
    · right; left; intro v hv
      have hh := he v hv
      dsimp [f] at hh
      split_ifs at hh <;> first | (exfalso; exact (by decide : (0:Fin 3) ≠ 2) hh) |
        (exfalso; exact (by decide : (1:Fin 3) ≠ 2) hh) | linarith
  have hfloor := ks2_monochromatic_bucket_floor (edge e) r (by omega) (hc e) y (aux e) (haux e) hcase
  have hl := ks2_column_energy_bound Z (coord e)
  rw [hlocal e] at hl
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hd : 0 < (r:ℝ)+2 := by positivity
  have hb : 4*(r:ℝ)/((r:ℝ)-1)^2 ≤ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith))).2
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (r:ℝ)-4 by linarith) (show (0:ℝ) ≤ r by positivity)]
  have ht : 0 ≤ (r:ℝ) - 4*(r:ℝ)/((r:ℝ)-1)^2 := by linarith
  rw [ks2_paper_beta]
  apply (div_le_iff₀ hd).2
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg _) hd.le)).mp
  rw [Real.sq_sqrt ht,mul_pow]
  have hh := (mul_le_mul_of_nonneg_left hfloor (sq_nonneg (ks2_paper_alpha r : ℝ))).trans hl
  have hα : (ks2_paper_alpha r : ℝ) = 1/((r:ℝ)+2) := by simp [ks2_paper_alpha]
  rw [hα,div_pow,one_pow,div_mul_eq_mul_div,one_mul] at hh
  exact (div_le_iff₀ (sq_pos_of_pos hd)).mp hh
