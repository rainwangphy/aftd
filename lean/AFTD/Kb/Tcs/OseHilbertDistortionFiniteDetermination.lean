import AFTD.Prelude
import AFTD.Kb.Tcs.EmbedsIntoHilbertWithDistortion
import AFTD.Kb.Physics.LinearPMapIsClosedClosureEq
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M

/-!
# ose_hilbert_distortion_finite_determination

Topic: algorithms   Node: 95ec4294cc2c

Provenance: formalization of a published result. Source: arXiv:1602.08426, Lemma 2.9(I), used in arXiv:2611.08546, §2.1. The proof uses compactness of the Gram matrices.

If D is nonnegative and every finite subspace of a metric space embeds in a real Hilbert space with distortion at most D, the entire metric space embeds in a real Hilbert space with the same distortion.
-/

open scoped Topology

namespace OSECompact
private theorem realize_operator_kernel.{u} {X : Type u} (K : Matrix X X (ℝ →L[ℝ] ℝ)) [Fact K.PosSemidef] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (f : X → H), ∀ x y,inner ℝ (f x) (f y)=inner ℝ (K y x 1) 1 := by
  let H := RKHS.OfKernel K
  refine ⟨H,inferInstance,inferInstance,inferInstance,fun x => RKHS.kerFun H x (1:ℝ),?_⟩
  intro x y
  have h := (RKHS.kernel_inner (H:=RKHS.OfKernel K) y x (1:ℝ) 1).symm
  rw [RKHS.OfKernel.kernel_ofKernel] at h
  exact h

set_option maxHeartbeats 900000 in
private theorem kernel_realization.{u} {X : Type u} (a : X → X → ℝ) (hs : ∀ x y,a x y=a y x)
    (hpos : ∀ c : X →₀ ℝ,0 ≤ ∑ i ∈ c.support,∑ j ∈ c.support,c i*c j*a i j) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (f : X → H), ∀ x y,inner ℝ (f x) (f y)=a x y := by
  classical
  let K : Matrix X X (ℝ →L[ℝ] ℝ) := fun x y => a x y • ContinuousLinearMap.id ℝ ℝ
  have hh : K.IsHermitian := Matrix.IsHermitian.ext (fun i j => by
    simp [K,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_id,hs j i])
  have hp : K.PosSemidef := by
    apply ((RKHS.posSemidef_tfae (K:=K) (𝕜:=ℝ) (V:=ℝ)).out 2 0).mp
    refine ⟨hh,?_⟩
    intro c
    change 0 ≤ ∑ i ∈ c.support,∑ j ∈ c.support,inner ℝ (K j i (c i)) (c j)
    convert hpos c using 1
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    simp [K,Real.inner_apply,hs j i] <;> ring
  let hK : Fact K.PosSemidef := ⟨hp⟩
  obtain ⟨H,M,I,C,f,hf⟩ := realize_operator_kernel K
  refine ⟨H,M,I,C,f,fun x y => ?_⟩
  rw [hf]
  simp [K,hs y x]

private theorem gram_nonneg {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : X → E) (c : X →₀ ℝ) : 0 ≤ ∑ i ∈ c.support, ∑ j ∈ c.support, c i*c j*inner ℝ (v i) (v j) := by
  have hh : ‖∑ i ∈ c.support,c i • v i‖^2 =
      ∑ i ∈ c.support,∑ j ∈ c.support,c i*c j*inner ℝ (v i) (v j) := by
    rw [←real_inner_self_eq_norm_sq,sum_inner]
    apply Finset.sum_congr rfl; intro i _
    rw [inner_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [real_inner_smul_left,real_inner_smul_right]; ring
  rw [←hh]; positivity
end OSECompact

theorem ose_hilbert_distortion_finite_determination.{u} (X : Type u) [MetricSpace X]
    (D : ℝ) (hD : 0≤D)
    (h : ∀ s : Finset X, EmbedsIntoHilbertWithDistortion (s : Set X) D) :
    EmbedsIntoHilbertWithDistortion X D := by
  classical
  cases isEmpty_or_nonempty X with
  | inl he =>
    letI : Fintype X := Fintype.ofIsEmpty
    exact ⟨EuclideanSpace ℝ X,inferInstance,inferInstance,inferInstance,fun _ => 0,fun x => isEmptyElim x⟩
  | inr hne =>
    let o : X := hne.some
    let t (s : Finset X) := insert o s
    choose H M I C f hf using fun s => h (t s)
    letI (s : Finset X) : NormedAddCommGroup (H s) := M s
    letI (s : Finset X) : InnerProductSpace ℝ (H s) := I s
    let base (s : Finset X) : t s := ⟨o,Finset.mem_insert_self _ _⟩
    let v (s : Finset X) (x : X) : H s := if hx : x ∈ t s then f s ⟨x,hx⟩-f s (base s) else 0
    have vnorm (s : Finset X) (x : X) : ‖v s x‖ ≤ D*dist x o := by
      by_cases hx : x ∈ t s
      · simpa only [v,dif_pos hx,←dist_eq_norm,Subtype.dist_eq,base] using (hf s ⟨x,hx⟩ (base s)).2
      · simp only [v,dif_neg hx,norm_zero]; positivity
    let b (p : X×X) := (D*dist p.1 o)*(D*dist p.2 o)
    let Z := ∀ p : X×X,Set.Icc (-b p) (b p)
    let g (s : Finset X) : Z := fun p => ⟨inner ℝ (v s p.1) (v s p.2),abs_le.mp
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul (vnorm s _) (vnorm s _) (norm_nonneg _) (by positivity)))⟩
    obtain ⟨G,hG⟩ := exists_clusterPt_of_compactSpace (Filter.map g Filter.atTop)
    have pass (S : Set Z) (hS : IsClosed S) (hh : ∀ᶠ s in Filter.atTop,g s ∈ S) : G ∈ S := by
      rw [←hS.closure_eq]
      exact hG.mem_closure_of_mem S hh
    let ev (p : X×X) (z : Z) : ℝ := (z p).val
    have hev (p : X×X) : Continuous (ev p) := continuous_subtype_val.comp (continuous_apply p)
    let A (x y : X) := ev (x,y) G
    have hsym (x y : X) : A x y = A y x := by
      exact pass {z | ev (x,y) z = ev (y,x) z} (isClosed_eq (hev _) (hev _))
        (Filter.Eventually.of_forall fun s => real_inner_comm (v s y) (v s x))
    have hpos (c : X →₀ ℝ) : 0 ≤ ∑ i ∈ c.support,∑ j ∈ c.support,c i*c j*A i j := by
      have hcont : Continuous (fun z : Z => ∑ i ∈ c.support,∑ j ∈ c.support,c i*c j*ev (i,j) z) :=
        continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => continuous_const.mul (hev _)
      exact pass _ (isClosed_le continuous_const hcont)
        (Filter.Eventually.of_forall fun s => OSECompact.gram_nonneg (v s) c)
    obtain ⟨H',M',I',C',F,hF⟩ := OSECompact.kernel_realization A hsym hpos
    refine ⟨H',M',I',C',F,fun x y => ?_⟩
    let q (z : Z) := ev (x,x) z - 2*ev (x,y) z+ev (y,y) z
    have hq : Continuous q := ((hev _).sub (continuous_const.mul (hev _))).add (hev _)
    have hsq : q G = dist (F x) (F y)^2 := by
      rw [dist_eq_norm,norm_sub_sq_real,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,
        hF,hF,hF]
    have he : ∀ᶠ s in Filter.atTop, g s ∈ {z : Z | dist x y^2 ≤ q z ∧ q z ≤ (D*dist x y)^2} := by
      filter_upwards [Filter.eventually_ge_atTop ({x,y} : Finset X)] with s hs
      have hx : x ∈ t s := Finset.mem_insert_of_mem (hs (by simp))
      have hy : y ∈ t s := Finset.mem_insert_of_mem (hs (by simp))
      have hEq : q (g s) = dist (f s ⟨x,hx⟩) (f s ⟨y,hy⟩)^2 := by
        change inner ℝ (v s x) (v s x)-2*inner ℝ (v s x) (v s y)+inner ℝ (v s y) (v s y)=_
        rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,←norm_sub_sq_real,
          show v s x-v s y=f s ⟨x,hx⟩-f s ⟨y,hy⟩ by simp [v,hx,hy],←dist_eq_norm]
      have hb := hf s ⟨x,hx⟩ ⟨y,hy⟩
      exact ⟨hEq ▸ pow_le_pow_left₀ dist_nonneg hb.1 2,hEq ▸ pow_le_pow_left₀ dist_nonneg hb.2 2⟩
    have hclosed : IsClosed {z : Z | dist x y^2 ≤ q z ∧ q z ≤ (D*dist x y)^2} :=
      (isClosed_le continuous_const hq).inter (isClosed_le hq continuous_const)
    obtain ⟨hlo,hhi⟩ := pass _ hclosed he
    rw [hsq] at hlo hhi
    exact ⟨(sq_le_sq₀ dist_nonneg dist_nonneg).mp hlo,(sq_le_sq₀ dist_nonneg (by positivity)).mp hhi⟩
