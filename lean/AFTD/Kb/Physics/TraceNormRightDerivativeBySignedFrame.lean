import AFTD.Prelude
import AFTD.Kb.Physics.CczFlowerNegativitySandwich
import AFTD.Kb.Tcs.MatrixPosSemidefTraceNormEqTrace
import AFTD.Kb.Tcs.MatrixTraceNorm

/-!
# trace_norm_right_derivative_by_signed_frame

Topic: quantum_mechanics   Node: 4d4a56dc797f

Provenance: helper lemma. OP-2906, IN-1494. Helper for the K₃,₃ rare-failure derivative. The rank-one bounds use the diagonal and outer-product lemmas from ccz_flower_negativity_sandwich. Experiments 74781, 74788 and 74791 give the finite witnesses, with generator k33_tangent_frame.

A real symmetric matrix curve has trace-norm right derivative d if a fixed unitary trace test and a signed rank-one approximation give matching values and derivatives z and d. The approximation may differ from the curve by any entrywise first-order flat remainder, including at singular matrices.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder
namespace TraceTangent
noncomputable section
set_option maxHeartbeats 1800000
variable {I : Type*} [Fintype I] [DecidableEq I]

lemma entry_bound {U : Matrix I I ℂ} (h : U*Uᴴ = 1) (i j : I) :
    |(U i j).re| ≤ 1 := by
  have a := congrArg (fun Y : Matrix I I ℂ => (Y i i).re) h
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.re_sum, Complex.ofReal_re, one_apply_eq,Complex.one_re] at a
  have b := single_le_sum (s:=univ) (f:=fun k => Complex.normSq (U i k))
    (fun k _ => Complex.normSq_nonneg _) (mem_univ j)
  rw [a, Complex.normSq_apply] at b
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (U i j).im]

lemma twist {U V : Matrix I I ℂ} (u : U*Uᴴ=1) (v : V*Vᴴ=1) (w : Vᴴ*V=1) :
    (V * U * Vᴴ) * (V * U * Vᴴ)ᴴ = 1 := by
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc,←Matrix.mul_assoc Vᴴ,w,Matrix.one_mul,Matrix.mul_assoc,
    ←Matrix.mul_assoc U,u,Matrix.one_mul,v]

lemma dual (A : Matrix I I ℂ) (ha : A.IsHermitian) :
    (∀ U : Matrix I I ℂ, U*Uᴴ=1 → |(U*A).trace.re| ≤ A.traceNorm) ∧
    ∃ U : Matrix I I ℂ, U*Uᴴ=1 ∧ (U*A).trace.re = A.traceNorm := by
  let V := ha.eigenvectorUnitary.val
  let d := ha.eigenvalues
  have v : V * Vᴴ=1 := ha.eigenvectorUnitary.property.2
  have w : Vᴴ * V=1 := ha.eigenvectorUnitary.property.1
  have eq : A = V * FlowerCut.diagR d * Vᴴ := by
    have h := ha.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have tn : A.traceNorm = ∑ i, |d i| := by
    rw [eq]
    exact (FlowerCut.tnconj ha.eigenvectorUnitary _).trans (FlowerCut.dnorm d)
  have tr (U : Matrix I I ℂ) : (U*A).trace.re = ∑ i, ((Vᴴ*U*V) i i).re*d i := by
    rw [eq,←Matrix.mul_assoc,trace_mul_cycle,←Matrix.mul_assoc]
    simp [FlowerCut.diagR,Matrix.trace,Complex.re_sum,Matrix.mul_diagonal]
  rw [tn]
  constructor
  · intro U hu
    have t : (Vᴴ*U*V)*(Vᴴ*U*V)ᴴ=1 := by
      simpa only [conjTranspose_conjTranspose] using
        (twist (V:=Vᴴ) hu (by rwa [conjTranspose_conjTranspose])
          (by rwa [conjTranspose_conjTranspose]))
    rw [tr]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (entry_bound t i i)
  · let S := FlowerCut.diagR (fun i => if d i < 0 then -1 else 1)
    have s : S*Sᴴ=1 := by
      unfold S FlowerCut.diagR
      rw [diagonal_conjTranspose,diagonal_mul_diagonal,←diagonal_one]
      congr 1
      funext i
      by_cases h : d i < 0 <;> simp [h]
    refine ⟨_,twist s v w,?_⟩
    rw [tr,←Matrix.mul_assoc Vᴴ,←Matrix.mul_assoc Vᴴ,w,Matrix.one_mul,
      Matrix.mul_assoc,w,Matrix.mul_one]
    apply sum_congr rfl
    intro i _
    by_cases h : d i < 0
    · simp [S,FlowerCut.diagR,h,abs_of_neg h]
    · simp [S,FlowerCut.diagR,h,abs_of_nonneg (le_of_not_gt h)]

def mat (f : I → I → ℝ) := Matrix.of fun i j => (f i j : ℂ)
def test (U : Matrix I I ℂ) (f : I → I → ℝ) :=
  ∑ i, ∑ j, (U i j).re * f j i

omit [DecidableEq I] in
lemma test_eq (U : Matrix I I ℂ) (f : I → I → ℝ) :
    test U f = (U*mat f).trace.re := by
  simp [test,mat,Matrix.trace,Matrix.mul_apply,Complex.re_sum]

lemma rank_one {U : Matrix I I ℂ} (hu : U*Uᴴ=1) (v : I → ℝ) :
    |test U (fun i j => v i*v j)| ≤ ∑ i, v i*v i := by
  have e : mat (fun i j => v i*v j) = FlowerCut.outer v := by
    ext i j
    simp [mat,FlowerCut.oa]
  have z := congrArg Complex.re (FlowerCut.op v).traceNorm_eq_trace
  simp only [Complex.ofReal_re,Matrix.trace,diag_apply,FlowerCut.oa,Complex.re_sum] at z
  rw [test_eq,e,←z]
  exact (dual _ (FlowerCut.op v).isHermitian).1 U hu
end
end TraceTangent
open Matrix Finset Filter Topology
namespace TraceTangent
noncomputable section
set_option maxHeartbeats 2000000
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]

lemma frame_bound {U : Matrix I I ℂ} (hu : U*Uᴴ=1) (a b : K → ℝ) (v : K → I → ℝ)
    (hb : ∀ k, |a k| ≤ b k) :
    test U (fun i j => ∑ k, a k*(v k i*v k j)) ≤ ∑ i, ∑ k, b k*(v k i*v k i) := by
  have e : test U (fun i j => ∑ k, a k*(v k i*v k j)) =
      ∑ k, a k*test U (fun i j => v k i*v k j) := by
    simp only [test,Finset.mul_sum]
    rw [Finset.sum_comm (f:=fun k i => ∑ j, a k*((U i j).re*(v k j*v k i)))]
    apply sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [e,Finset.sum_comm (f:=fun i k => b k*(v k i*v k i))]
  apply sum_le_sum
  intro k _
  rw [←Finset.mul_sum]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (hb k) (rank_one hu _) (abs_nonneg _) ((abs_nonneg _).trans (hb k))

lemma both (f g : I → I → ℝ) (sy : ∀ i j, f i j=f j i)
    {U : Matrix I I ℂ} (hu : U*Uᴴ=1) (a b : K → ℝ) (v : K → I → ℝ)
    (hb : ∀ k, |a k| ≤ b k) (hg : ∀ i j, g i j = ∑ k, a k*(v k i*v k j)) :
    test U f ≤ (mat f).traceNorm ∧
    (mat f).traceNorm ≤ (∑ i, ∑ k, b k*(v k i*v k i)) + ∑ i, ∑ j, |f j i-g j i| := by
  have herm : (mat f).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    simp [mat,sy i j]
  obtain ⟨l,V,hv,e⟩ := dual _ herm
  constructor
  · rw [test_eq]
    exact (le_abs_self _).trans (l U hu)
  · have x : test V g ≤ ∑ i, ∑ k, b k*(v k i*v k i) := by
      rw [show g = _ from funext fun i => funext (hg i)]
      exact frame_bound hv a b v hb
    rw [←e,←test_eq]
    refine le_trans ?_ (add_le_add_left x _)
    rw [←sub_le_iff_le_add']
    simp only [test,←sum_sub_distrib,←mul_sub]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (entry_bound hv i j)

lemma abs_flat {f : ℝ → ℝ} (hf : HasDerivAt f 0 0) (z : f 0 = 0) :
    HasDerivAt (fun t => |f t|) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_zero_iff_abs_tendsto_zero]
  simpa [smul_eq_mul,z,abs_mul,Function.comp_def] using hf.tendsto_slope_zero.abs

lemma squeeze (l m r : ℝ → ℝ) (z d : ℝ)
    (hl : l 0=z) (hr : r 0=z) (dl : HasDerivAt l d 0) (dr : HasDerivAt r d 0)
    (hm : ∀ t, 0 ≤ t → l t ≤ m t ∧ m t ≤ r t) :
    Tendsto (fun t => (m t-m 0)/t) (𝓝[>] 0) (𝓝 d) := by
  have v : m 0=z := le_antisymm ((hm 0 le_rfl).2.trans_eq hr) (hl.symm.trans_le (hm 0 le_rfl).1)
  have quot (f : ℝ → ℝ) (df : HasDerivAt f d 0) :
      Tendsto (fun t => (f t-f 0)/t) (𝓝[>] 0) (𝓝 d) := by
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using
      df.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (quot l dl) (quot r dr)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have h : 0 < t := ht
    rw [hl,v]
    exact div_le_div_of_nonneg_right (sub_le_sub (hm t h.le).1 le_rfl) h.le
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have h : 0 < t := ht
    rw [hr,v]
    exact div_le_div_of_nonneg_right (sub_le_sub (hm t h.le).2 le_rfl) h.le
end
end TraceTangent
open Matrix Finset Filter Topology TraceTangent
set_option maxHeartbeats 2500000

theorem trace_norm_right_derivative_by_signed_frame
    {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]
    (f g : ℝ → I → I → ℝ) (df : I → I → ℝ)
    (a b : ℝ → K → ℝ) (v : ℝ → K → I → ℝ)
    (U : Matrix I I ℂ) (z d : ℝ)
    (hu : U*Uᴴ=1) (sy : ∀ t i j, f t i j=f t j i)
    (hb : ∀ t, 0 ≤ t → ∀ k, |a t k| ≤ b t k)
    (hg : ∀ t i j, g t i j = ∑ k, a t k*(v t k i*v t k j))
    (h0 : ∀ i j, f 0 i j=g 0 i j)
    (hf : ∀ i j, HasDerivAt (fun t => f t i j) (df i j) 0)
    (hdg : ∀ i j, HasDerivAt (fun t => g t i j) (df i j) 0)
    (l0 : test U (f 0)=z) (l1 : test U df=d)
    (r0 : (∑ i, ∑ k, b 0 k*(v 0 k i*v 0 k i)) = z)
    (r1 : HasDerivAt (fun t => ∑ i, ∑ k, b t k*(v t k i*v t k i)) d 0) :
    Tendsto (fun t => ((mat (f t)).traceNorm - (mat (f 0)).traceNorm)/t)
      (𝓝[>] 0) (𝓝 d) := by
  have lower : HasDerivAt (fun t => test U (f t)) d 0 := by
    rw [←l1]
    unfold test
    exact HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ =>
      (hf j i).const_mul (U i j).re))
  have err (i j : I) : HasDerivAt (fun t => |f t j i-g t j i|) 0 0 := by
    apply abs_flat (f:=fun t => f t j i-g t j i)
    · have k := (hf j i).sub (hdg j i)
      rw [sub_self] at k
      exact k
    · exact sub_eq_zero.mpr (h0 j i)
  have flat : HasDerivAt (fun t => ∑ i, ∑ j, |f t j i-g t j i|) 0 0 := by
    simpa using (HasDerivAt.fun_sum (u:=univ) (fun i _ =>
      HasDerivAt.fun_sum (u:=univ) (fun j _ => err i j)))
  refine TraceTangent.squeeze (fun t => test U (f t)) (fun t => (mat (f t)).traceNorm)
    (fun t => (∑ i, ∑ k, b t k*(v t k i*v t k i)) + ∑ i, ∑ j, |f t j i-g t j i|)
    z d l0 ?_ lower ?_ (fun t ht => both _ _ (sy t) hu _ _ _ (hb t ht) (hg t))
  · simp [h0,r0]
  · have k := r1.add flat
    rw [add_zero] at k
    exact k
