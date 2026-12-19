import AFTD.Prelude
import AFTD.Kb.Tcs.EuclideanEqualRowEnergyUnitImagesIntersect

/-!
# qubit_four_ellipsoid_gap

Topic: quantum   Node: 73163eb67f16

Provenance: helper lemma. The self-dual and anti-self-dual restriction step in the proposed dimension-four proof of OP-3544, IN-1947. Experiments 60652 and 60653.

Let X and Y be real 3 by 3 matrices given by their rows and let p ≥ q ≥ 0 be their respective Frobenius norms. There are real Euclidean unit vectors u and v with ‖Xu − Yv‖ ≤ p−q.
-/

set_option maxHeartbeats 1000000

theorem qubit_four_ellipsoid_gap
    (X Y : Fin 3 → EuclideanSpace ℝ (Fin 3)) (p q : ℝ) (hq : 0 ≤ q) (hpq : q ≤ p)
    (hx : p^2 = ∑ i, ‖X i‖^2) (hy : q^2 = ∑ i, ‖Y i‖^2) :
    ∃ u v : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      ‖(WithLp.toLp 2 (fun i => inner ℝ (X i) u) : EuclideanSpace ℝ (Fin 3)) -
       (WithLp.toLp 2 (fun i => inner ℝ (Y i) v) : EuclideanSpace ℝ (Fin 3))‖ ≤ p-q := by
  have eq : ∑ i, ‖q • X i‖^2 = ∑ i, ‖p • Y i‖^2 := by
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← Finset.mul_sum,← hx,← hy]
    ring
  obtain ⟨u,v,hu,hv,he⟩ := euclidean_equal_row_energy_unit_images_intersect
    (fun i => q • X i) (fun i => p • Y i) eq
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i => inner ℝ (X i) u)
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i => inner ℝ (Y i) v)
  refine ⟨u,v,hu,hv,show ‖x-y‖ ≤ p-q from ?_⟩
  have hp := hq.trans hpq
  have bnd (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) (r : ℝ) (hr : 0 ≤ r)
      (hz : r^2 = ∑ i, ‖Z i‖^2) (w : EuclideanSpace ℝ (Fin 3)) (hw : ‖w‖ = 1) :
      ‖(WithLp.toLp 2 (fun i => inner ℝ (Z i) w) : EuclideanSpace ℝ (Fin 3))‖ ≤ r := by
    apply le_of_sq_le_sq _ hr
    rw [EuclideanSpace.norm_sq_eq,hz]
    apply Finset.sum_le_sum
    intro i _
    have hh := norm_inner_le_norm (𝕜 := ℝ) (Z i) w
    rw [hw,mul_one] at hh
    exact pow_le_pow_left₀ (norm_nonneg _) hh 2
  have bx : ‖x‖ ≤ p := bnd X p hp hx u hu
  rcases hp.eq_or_lt with e|hpos
  · have by' : ‖y‖ ≤ q := bnd Y q hq hy v hv
    exact (norm_sub_le x y).trans (by linarith)
  · have key : q • x = p • y := by
      ext i
      simpa [x,y,real_inner_smul_left] using he i
    have r : p • (x - y) = (p-q) • x := by rw [smul_sub,sub_smul,key]
    apply le_of_mul_le_mul_left _ hpos
    have hr := congrArg norm r
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp,
      abs_of_nonneg (sub_nonneg.mpr hpq)] at hr
    rw [hr,mul_comm p]
    exact mul_le_mul_of_nonneg_left bx (sub_nonneg.mpr hpq)
