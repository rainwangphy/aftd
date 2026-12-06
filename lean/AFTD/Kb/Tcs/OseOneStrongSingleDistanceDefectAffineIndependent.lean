import AFTD.Prelude
import AFTD.Kb.Tcs.IsOneStronglyEuclidean

/-!
# ose_one_strong_single_distance_defect_affine_independent

Topic: algorithms   Node: 8049f64bc68c

Provenance: helper lemma. OP-1304. Related work: arXiv:2611.08546, sections 1 and 6, and previously checked AFTD cube results.

Let a finite family in a one-strongly Euclidean set have the distances of vectors v_i in a real inner-product space. Suppose for each j there are an ambient probe x and a model vector w with all terminal-to-probe distances agreeing except at j. Then the v_i are affinely independent.
-/

namespace OSEProbe
private theorem moment {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : I → ℝ) (hc : ∑ i, c i = 0) (v : I → E) (z : E) :
    ∑ i, c i * dist (v i) z^2 = ∑ i, c i * ‖v i‖^2 - 2*inner ℝ (∑ i, c i • v i) z := by
  rw [sum_inner]
  simp only [real_inner_smul_left]
  have hp (i : I) : c i * dist (v i) z^2 =
      c i*‖v i‖^2 - 2*(c i*inner ℝ (v i) z) + c i*‖z‖^2 := by
    rw [dist_eq_norm,norm_sub_sq_real]; ring
  simp_rw [hp]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,hc,zero_mul,add_zero]

private theorem transfer {I E F : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (c : I → ℝ) (hc : ∑ i,c i=0)
    (v : I → E) (hv : ∑ i,c i • v i=0) (f : I → F)
    (hf : ∀ i j, dist (f i) (f j)=dist (v i) (v j)) (j₀ : I) (x : E) (y : F) :
    ∑ i,c i*dist (f i) y^2 = ∑ i,c i*dist (v i) x^2 := by
  let w := ∑ i,c i • f i
  let K := ∑ i,c i*‖f i‖^2
  let J := ∑ i,c i*‖v i‖^2
  have hval (j : I) : 2*inner ℝ w (f j)=K-J := by
    have he : ∑ i,c i*dist (f i) (f j)^2 = ∑ i,c i*dist (v i) (v j)^2 := by simp only [hf]
    rw [moment c hc f,moment c hc v,hv] at he
    simp only [inner_zero_left,mul_zero,sub_zero] at he
    dsimp [w,K,J]; linarith
  have hh : 2*‖w‖^2 = 0 := by
    calc 2*‖w‖^2 = 2*inner ℝ w (∑ i,c i • f i) := by rw [←real_inner_self_eq_norm_sq]
         _ = ∑ i,c i*(2*inner ℝ w (f i)) := by
           rw [inner_sum,Finset.mul_sum]
           apply Finset.sum_congr rfl; intro i _; rw [real_inner_smul_right]; ring
         _ = (∑ i,c i)*(K-J) := by simp only [hval,Finset.sum_mul]
         _ = 0 := by rw [hc,zero_mul]
  have hw : w=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg w])
  have hK := hval j₀
  rw [hw,inner_zero_left,mul_zero] at hK
  rw [moment c hc f,moment c hc v,hv]
  change K-2*inner ℝ w y = J-2*inner ℝ 0 x
  rw [hw,inner_zero_left,inner_zero_left,mul_zero,sub_zero,sub_zero]
  linarith
end OSEProbe

theorem ose_one_strong_single_distance_defect_affine_independent
    {I E X : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]
    (U : Set X) (hU : IsOneStronglyEuclidean U) (s : I → X) (hs : ∀ i,s i ∈ U) (v : I → E)
    (hv : ∀ i j, dist (s i) (s j)=dist (v i) (v j))
    (hp : ∀ j, ∃ (x : X) (w : E), dist (s j) x ≠ dist (v j) w ∧
      ∀ i, i≠j → dist (s i) x = dist (v i) w) : AffineIndependent ℝ v := by
  classical
  apply (affineIndependent_iff_of_fintype ℝ v).2
  intro c hc hzero j
  rw [Finset.weightedVSub_eq_linear_combination _ hc] at hzero
  obtain ⟨x,w,hj,hother⟩ := hp j
  obtain ⟨H,_,_,_,f,hf⟩ := hU x
  let l (i : I) : (U ∪ {x} : Set X) := ⟨s i,Or.inl (hs i)⟩
  let z : (U ∪ {x} : Set X) := ⟨x,Or.inr rfl⟩
  have h := OSEProbe.transfer c hc v hzero (fun i => f (l i))
      (fun i j => (hf.dist_eq _ _).trans (hv i j)) j w (f z)
  have hdist (i : I) : dist (f (l i)) (f z) = dist (s i) x := hf.dist_eq _ _
  simp only [hdist] at h
  have eq : c j*(dist (s j) x^2-dist (v j) w^2)=0 :=
    calc _ = ∑ i,c i*(dist (s i) x^2-dist (v i) w^2) := by
             symm; apply Finset.sum_eq_single j
             · intro i _ hne; rw [hother i hne,sub_self,mul_zero]
             · simp
         _ = 0 := by simp_rw [mul_sub]; rw [Finset.sum_sub_distrib,h,sub_self]
  apply (mul_eq_zero.mp eq).resolve_right
  intro e
  apply hj
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (sub_eq_zero.mp e)
