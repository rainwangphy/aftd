import AFTD.Prelude
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# qubit_three_score_support

Topic: quantum   Node: e3b76b063da1

Provenance: helper lemma. Step toward the three-outcome lower bound qubit_center_readout in OP-4063. Related work includes arXiv:2612.14414 on rank-two scalar compressions.

Let h,u,v,d be triples of reals with every hᵢ positive. Assume that for all real x,y,z with x²+y²+z²=z, the sum of real square roots of hᵢ²+x uᵢ+y vᵢ+z dᵢ is at most the sum of hᵢ, taking a negative argument to zero. Then the sums of uᵢ/hᵢ and vᵢ/hᵢ vanish and the sum of dᵢ/hᵢ is nonpositive.
-/

open Finset Filter Set
open scoped Topology
namespace QutritSphere
noncomputable section
set_option maxHeartbeats 800000

lemma ray (u v d : Fin 3 → ℝ) :
    ∃ p q r : ℝ, 0 < p^2+q^2+r^2 ∧ ∀ i, 0 ≤ p*u i + q*v i + r*d i := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => x 0*u i.castSucc + x 1*v i.castSucc + x 2*d i.castSucc
      map_add' := by intro x y; funext i; simp; ring
      map_smul' := by intro a x; funext i; simp; ring }
  have h : LinearMap.ker L ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have a : x 0*u 0+x 1*v 0+x 2*d 0=0 := congrFun (LinearMap.mem_ker.mp hx) 0
  have b : x 0*u 1+x 1*v 1+x 2*d 1=0 := congrFun (LinearMap.mem_ker.mp hx) 1
  have c : 0 < x 0^2+x 1^2+x 2^2 := by
    by_contra! hc
    apply hne
    funext j
    fin_cases j <;> simp <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  rcases le_total 0 (x 0*u 2+x 1*v 2+x 2*d 2) with g|g
  · refine ⟨x 0,x 1,x 2,c,?_⟩
    intro i
    fin_cases i
    exact a.ge
    exact b.ge
    exact g
  · refine ⟨-x 0,-x 1,-x 2,by simpa using c,?_⟩
    intro i
    fin_cases i
    · change 0 ≤ -x 0*u 0 + -x 1*v 0 + -x 2*d 0; linarith
    · change 0 ≤ -x 0*u 1 + -x 1*v 1 + -x 2*d 1; linarith
    · change 0 ≤ -x 0*u 2 + -x 1*v 2 + -x 2*d 2; linarith

lemma meet (A B C : ℝ) (ha : 0 < A) (hc : C ≤ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ A*t^2+B*t+C=0 := by
  have h : B^2 ≤ B^2-4*A*C := by nlinarith
  have e := Real.sq_sqrt ((sq_nonneg B).trans h)
  have l : B ≤ Real.sqrt (B^2-4*A*C) := by
    nlinarith [Real.sqrt_nonneg (B^2-4*A*C)]
  refine ⟨(Real.sqrt (B^2-4*A*C)-B)/(2*A),div_nonneg (by linarith) (by positivity),?_⟩
  generalize Real.sqrt (B^2-4*A*C) = z at *
  field_simp
  linear_combination e

lemma inside (h u v d : Fin 3 → ℝ)
    (b : ∀ x y z : ℝ, x^2+y^2+z^2=z →
      ∑ i, Real.sqrt (h i^2+x*u i+y*v i+z*d i) ≤ ∑ i, h i)
    (x y z : ℝ) (hc : x^2+y^2+z^2 ≤ z) :
    ∑ i, Real.sqrt (h i^2+x*u i+y*v i+z*d i) ≤ ∑ i, h i := by
  obtain ⟨p,q,r,ha,g⟩ := ray u v d
  obtain ⟨t,ht,e⟩ := meet _ (2*p*x+2*q*y+2*r*z-r) _ ha (sub_nonpos.mpr hc)
  refine le_trans (sum_le_sum ?_) (b (x+t*p) (y+t*q) (z+t*r) (by linear_combination e))
  intro i _
  apply Real.sqrt_le_sqrt
  linarith only [mul_nonneg ht (g i)]

lemma boundedSlope (a b : ℝ) (h : ∀ t : ℝ, t*a+b ≤ 0) : a = 0 := by
  by_contra ha
  have := h ((1-b)/a)
  rw [div_mul_cancel₀ _ ha] at this
  linarith

end
end QutritSphere

theorem qubit_three_score_support (h u v d : Fin 3 → ℝ) (hp : ∀ i, 0 < h i)
    (b : ∀ x y z : ℝ, x^2+y^2+z^2=z →
      ∑ i, Real.sqrt (h i^2+x*u i+y*v i+z*d i) ≤ ∑ i, h i) :
    (∑ i, u i / h i) = 0 ∧ (∑ i, v i / h i) = 0 ∧ (∑ i, d i / h i) ≤ 0 := by
  have first (p q : ℝ) :
      p*(∑ i, u i/h i)+q*(∑ i, v i/h i)+(∑ i, d i/h i) ≤ 0 := by
    let c := fun i => p*u i+q*v i+d i
    let f := fun t : ℝ => ∑ i, Real.sqrt (h i^2+t*c i)
    have hd : HasDerivAt f (∑ i, c i/(2*h i)) 0 := by
      apply HasDerivAt.fun_sum
      intro i _
      have g : HasDerivAt (fun t : ℝ => h i^2+t*c i) (c i) 0 := by
        simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (c i)).const_add (h i^2)
      simpa only [zero_mul,add_zero,Real.sqrt_sq (hp i).le] using
        g.sqrt (by simp [(hp i).ne'])
    have hf : f 0 = ∑ i, h i := by
      exact sum_congr rfl fun i _ => by rw [zero_mul,add_zero,Real.sqrt_sq (hp i).le]
    have hh : (∑ i, c i/(2*h i)) ≤ 0 := by
      apply le_of_tendsto hd.tendsto_slope_zero_right
      have pos : 0 < (1+p^2+q^2)⁻¹ := by positivity
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pos)] with t ht he
      change 0 < t at ht
      change t < _ at he
      rw [← one_div] at he
      have he' := (lt_div_iff₀ (by positivity : 0 < 1+p^2+q^2)).mp he
      have hx : (t*p)^2+(t*q)^2+t^2 ≤ t := by
        nlinarith only [mul_le_mul_of_nonneg_left he'.le ht.le]
      simp only [zero_add,smul_eq_mul,hf]
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      apply sub_nonpos.mpr
      refine le_trans ?_ (QutritSphere.inside h u v d b _ _ _ hx)
      exact le_of_eq (sum_congr rfl fun i _ => by unfold c; congr 1; ring)
    rw [← show (2:ℝ)*(∑ i, c i/(2*h i)) =
        p*(∑ i, u i/h i)+q*(∑ i, v i/h i)+(∑ i, d i/h i) from by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold c; ring]
    linarith
  exact ⟨QutritSphere.boundedSlope _ (∑ i, d i/h i) fun t => by simpa using first t 0,
    QutritSphere.boundedSlope _ (∑ i, d i/h i) fun t => by simpa using first 0 t,
    by simpa using first 0 0⟩
