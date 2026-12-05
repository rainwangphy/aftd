import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteQuadratureRationalKernelGap
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace

/-!
# finite_quadrature_absolute_moment_extremality

Topic: online_algorithms   Node: 7f66c2b6968e

Provenance: helper lemma. Helper for OP-3053. The squared-node quadrature comparison specializes the sign principle of the classical Gaussian quadrature remainder, NIST DLMF 3.5(v), equation 3.5.19. The proof here uses the finite rational kernel identity and integration, including at zero radii.

For two finite rules on nonnegative radii, assume they agree on polynomials of the squared radius of degree less than twice the number of radii in the second rule. If the first rule has nonnegative weights, its mean radius is at most that of the second. The inequality is strict if the first has a positive atom at a new radius.
-/

open Finset Polynomial Filter Topology

private theorem kernel_mean_primitive_deriv (a u : ℝ) (hu : 0<u) :
    HasDerivAt (fun T : ℝ => a*Real.arctan (T/a)) (a^2/(a^2+u^2)) u := by
  by_cases ha : a=0
  · simp [ha,hasDerivAt_const]
  · have h := ((((hasDerivAt_id u).div_const a).arctan).const_mul a)
    apply h.congr_deriv
    dsimp only [id_eq]
    have hden : 1+(u/a)^2≠0 := by positivity
    have hu' : a^2+u^2≠0 := by positivity
    field_simp [ha,hden,hu'] <;> ring

private theorem kernel_mean_primitive_limit (a : ℝ) (ha : 0≤ a) :
    Tendsto (fun T : ℝ => a*Real.arctan (T/a)) atTop (𝓝 (a*(Real.pi/2))) := by
  rcases ha.eq_or_lt with h|h
  · simp [← h]
  · exact (Real.tendsto_arctan_atTop.mono_right inf_le_left |>.comp (tendsto_id.atTop_div_const h)).const_mul a

theorem finite_quadrature_absolute_moment_extremality {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (x w : A → ℝ) (y v : B → ℝ) (hw : ∀ i,0≤ w i)
    (hx : ∀ i,0≤ x i) (hy : ∀ j,0≤ y j)
    (mom : ∀ P : Polynomial ℝ, P.natDegree<2*Fintype.card B →
      (∑ i,w i*P.eval ((x i)^2))=∑ j,v j*P.eval ((y j)^2)) :
    (∑ i,w i*x i)≤ ∑ j,v j*y j ∧
    ((∃ i,0<w i ∧ ∀ j,x i≠y j) → (∑ i,w i*x i)<∑ j,v j*y j) := by
  classical
  let H := fun (a T : ℝ) => a*Real.arctan (T/a)
  let K := fun (a T : ℝ) => a^2/(a^2+T^2)
  let F := fun T => (∑ j,v j*H (y j) T)-(∑ i,w i*H (x i) T)
  let G := fun T => (∑ j,v j*K (y j) T)-(∑ i,w i*K (x i) T)
  let L := ((∑ j,v j*y j)-(∑ i,w i*x i))*(Real.pi/2)
  have f₀ : F 0=0 := by simp [F,H]
  have cont : Continuous F := by dsimp only [F,H]; fun_prop
  have deriv (T : ℝ) (ht : 0<T) : HasDerivAt F (G T) T :=
    (HasDerivAt.fun_sum (fun j _ => (kernel_mean_primitive_deriv (y j) T ht).const_mul (v j))).sub
      (HasDerivAt.fun_sum (fun i _ => (kernel_mean_primitive_deriv (x i) T ht).const_mul (w i)))
  have identity (T : ℝ) (ht : 0<T) := finite_quadrature_rational_kernel_gap
    (fun i => (x i)^2) w (fun j => (y j)^2) v (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    mom (T^2) (sq_pos_of_pos ht)
  have nonneg (T : ℝ) (ht : 0<T) : 0≤ G T := by
    rw [show G T=_ from identity T ht]
    exact sum_nonneg (fun i _ => mul_nonneg (hw i) (by positivity))
  have interior_pos (T : ℝ) (ht : T∈interior (Set.Ici (0:ℝ))) : 0<T := by
    rwa [interior_Ici] at ht
  have mono : MonotoneOn F (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) cont.continuousOn
      (fun T ht => (deriv T (interior_pos T ht)).hasDerivWithinAt) (fun T ht => nonneg T (interior_pos T ht))
  have fLim : Tendsto F atTop (𝓝 L) := by
    have left := tendsto_finsetSum (univ:Finset B) (fun j _ => (kernel_mean_primitive_limit (y j) (hy j)).const_mul (v j))
    have right := tendsto_finsetSum (univ:Finset A) (fun i _ => (kernel_mean_primitive_limit (x i) (hx i)).const_mul (w i))
    convert left.sub right using 1
    dsimp only [L]
    simp only [← mul_assoc,← sum_mul,sub_mul]
  have bound (u : ℝ) (hu : 0≤ u) : F u≤ L := by
    apply ge_of_tendsto fLim
    filter_upwards [eventually_ge_atTop u] with T hT
    exact mono hu (hu.trans hT) hT
  have ppos : 0<Real.pi/2 := by positivity
  constructor
  · have h := bound 0 le_rfl
    rw [f₀] at h
    change 0≤ ((∑ j,v j*y j)-(∑ i,w i*x i))*(Real.pi/2) at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h ppos)
  · rintro ⟨i,hi,hneq⟩
    have increasing : StrictMonoOn F (Set.Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _) cont.continuousOn
      intro T hT
      have ht := interior_pos T hT
      rw [(deriv T ht).deriv,show G T=_ from identity T ht]
      apply sum_pos' (fun j _ => mul_nonneg (hw j) (by positivity))
      refine ⟨i,mem_univ _,mul_pos hi (div_pos (mul_pos (sq_pos_of_pos ht) ?_) ?_)⟩
      · apply sq_pos_of_ne_zero
        exact prod_ne_zero_iff.mpr (fun j _ => sub_ne_zero.mpr (fun h => hneq j ((sq_eq_sq₀ (hx i) (hy j)).mp h)))
      · apply mul_pos
        · apply sq_pos_of_ne_zero
          exact prod_ne_zero_iff.mpr (fun j _ => ne_of_lt (by nlinarith only [sq_pos_of_pos ht,sq_nonneg (y j)]))
        · positivity
    have h := (increasing (show 0∈Set.Ici (0:ℝ) by simp) (show (1:ℝ)∈Set.Ici 0 by norm_num) zero_lt_one).trans_le (bound 1 zero_le_one)
    rw [f₀] at h
    change 0<((∑ j,v j*y j)-(∑ i,w i*x i))*(Real.pi/2) at h
    exact sub_pos.mp (pos_of_mul_pos_left h ppos.le)
