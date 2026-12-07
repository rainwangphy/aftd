import AFTD.Prelude
import AFTD.Kb.Tcs.EmbedsIntoHilbertWithDistortion

/-!
# ose_finite_hilbert_negative_type_witness

Topic: algorithms   Node: 794645d4c406

Provenance: formalization of a published result. Source: Metric Spaces and Positive Definite Functions (1938), https://doi.org/10.1090/S0002-9947-1938-1501980-0, §1.

For every finite metric space X which does not satisfy EmbedsIntoHilbertWithDistortion X 1, there is a function c from X to the reals with sum zero and strictly positive double sum of c(i)c(j)dist(i,j)² over all ordered pairs.
-/

open scoped MatrixOrder

theorem ose_finite_hilbert_negative_type_witness.{u} (X : Type u) [Fintype X] [MetricSpace X]
    (hX : ¬EmbedsIntoHilbertWithDistortion X 1) :
    ∃ c : X → ℝ, (∑ i,c i)=0 ∧ 0<∑ i,∑ j,c i*c j*dist i j^2 := by
  classical
  by_contra! h
  apply hX
  cases isEmpty_or_nonempty X with
  | inl he =>
    exact ⟨EuclideanSpace ℝ X,inferInstance,inferInstance,inferInstance,fun _ => 0,fun x => isEmptyElim x⟩
  | inr hn =>
    let o := hn.some
    let a (i : X) := dist i o^2
    let G : Matrix X X ℝ := fun i j => (a i+a j-dist i j^2)/2
    have hrow (j : X) : G o j=0 := by simp [G,a,dist_comm o j]
    have hcol (j : X) : G j o=0 := by simp [G,a]
    have hquad (v : X → ℝ) : 0≤∑ i,∑ j,v i*v j*G i j := by
      let w (i : X) := v i-(if i=o then ∑ j,v j else 0)
      have hz : ∑ i,w i=0 := by simp [w,Finset.sum_sub_distrib]
      have centered (f : X → ℝ) (hf : f o=0) : ∑ i,w i*f i=∑ i,v i*f i := by
        simp [w,sub_mul,ite_mul,Finset.sum_sub_distrib,hf]
      have z1 : ∑ i,∑ j,w i*w j*a i=0 := by
        simp_rw [show ∀ i j,w i*w j*a i=(w i*a i)*w j by intro i j; ring,
          ←Finset.mul_sum,hz,mul_zero,Finset.sum_const_zero]
      have z2 : ∑ i,∑ j,w i*w j*a j=0 := by
        simp_rw [mul_assoc,←Finset.mul_sum,←Finset.sum_mul,hz,zero_mul]
      have zz : ∑ i,∑ j,w i*w j*G i j=∑ i,∑ j,v i*v j*G i j := by
        simp_rw [mul_assoc,←Finset.mul_sum]
        have h₁ (i : X) : ∑ j,w j*G i j=∑ j,v j*G i j := centered _ (hcol i)
        simp_rw [h₁]
        apply centered
        simp [hrow]
      have rel (i j : X) : w i*w j*dist i j^2 =
          w i*w j*a i+w i*w j*a j-2*(w i*w j*G i j) := by dsimp [G] <;> ring
      have neg := h w hz
      simp_rw [rel,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at neg
      rw [z1,z2,zz] at neg
      linarith
    have hp : G.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun i j => by simp [G,dist_comm j i,add_comm])
      (fun v => by
        simpa only [Matrix.mulVec,dotProduct,Pi.star_apply,star_trivial,Finset.mul_sum,
          mul_left_comm,mul_comm,mul_assoc] using hquad v)
    obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
    let f (x : X) : EuclideanSpace ℝ X := WithLp.toLp 2 (B.col x)
    have hip (i j : X) : inner ℝ (f i) (f j)=G i j := by
      rw [hB,PiLp.inner_apply,Matrix.mul_apply]
      simp [f,Matrix.star_eq_conjTranspose,Matrix.col,RCLike.inner_apply,mul_comm]
    have hnorm (i : X) : ‖f i‖^2=a i := by rw [←real_inner_self_eq_norm_sq,hip]; simp [G] <;> ring
    refine ⟨EuclideanSpace ℝ X,inferInstance,inferInstance,inferInstance,f,fun i j => ?_⟩
    have hd : dist (f i) (f j)=dist i j := by
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      rw [dist_eq_norm,norm_sub_sq_real,hnorm,hnorm,hip]
      dsimp [G] <;> ring
    simp [hd]
