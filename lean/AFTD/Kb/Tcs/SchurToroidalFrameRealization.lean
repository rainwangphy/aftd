import AFTD.Prelude
import AFTD.Kb.Tcs.SchurToroidalTwoCoordinateTest
import AFTD.Kb.Tcs.SchurToroidalFiniteFrames
import AFTD.Kb.Tcs.SchurToroidalPositiveRange
import AFTD.Kb.Tcs.SchurFiniteFeatureEnsemble
import AFTD.Kb.Tcs.IsToroidal
import AFTD.Kb.Tcs.ToroidalRank
import AFTD.Kb.Tcs.C

/-!
# schur_toroidal_frame_realization

Topic: quantum   Node: a16b8af649e0

Provenance: helper lemma. Helper for OP-3980, proposed here. Compare arXiv:2003.14405, §5 on toroidal correlation matrices.

For a frame with finitely many normalized phase solutions and a selection of d > 0 independent projector entries including every input against the anchor, there exists a toroidal correlation matrix on the input and test coordinates. Its ordinary rank is the number of input coordinates and its toroidal rank is d.
-/

open Finset Module Submodule Matrix
open scoped Matrix ComplexOrder ComplexConjugate
set_option maxHeartbeats 2400000
set_option maxRecDepth 4500
namespace SC2303.Frame
noncomputable section
variable {I K J : Type} {n : ℕ} (F : Frame I K J) (e : Fin n ≃ I ⊕ K)

def lift : (I → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun x i := Sum.elim x (F.test x) (e i)
  map_add' x y := by
    funext i
    simp only [map_add,Pi.add_apply]
    cases e i <;> rfl
  map_smul' z x := by
    funext i
    simp only [map_smul,RingHom.id_apply,Pi.smul_apply]
    cases e i <;> rfl

theorem left (x) (i : I) : F.lift e x (e.symm (.inl i)) = x i := by simp [lift]
theorem right (x) (k : K) : F.lift e x (e.symm (.inr k)) = F.test x k := by simp [lift]
theorem inject : Function.Injective (F.lift e) := by
  intro x y h
  funext i
  simpa only [left] using congrFun h (e.symm (.inl i))

theorem unimod (x : F.points) (i : Fin n) : ‖F.lift e x.val i‖ = 1 := by
  obtain ⟨i,rfl⟩ := e.symm.surjective i
  cases i with
  | inl i => rw [F.left]; exact x.property.2.1 i
  | inr k => rw [F.right]; exact x.property.2.2 k

def extract (M : Matrix (Fin n) (Fin n) ℂ) (j : J) : ℂ :=
  M (e.symm (.inl (F.entry j).1)) (e.symm (.inl (F.entry j).2))

theorem normalize (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ = 1) (hm : u ∈ LinearMap.range (F.lift e)) :
    ∃ y : F.points, F.extract e (vecMulVec u (star u)) = flip F.feature y := by
  obtain ⟨x,rfl⟩ := hm
  have nx (i) : ‖x i‖ = 1 := by simpa only [left] using hu (e.symm (.inl i))
  have nt (k) : ‖F.test x k‖ = 1 := by simpa only [right] using hu (e.symm (.inr k))
  let c := conj (x F.base)
  have hc : ‖c‖ = 1 := by simp [c,nx]
  have hp : c • x ∈ F.points := by
    refine ⟨?_,fun i => ?_,fun k => ?_⟩
    · rw [Pi.smul_apply,smul_eq_mul,mul_comm]
      exact (phase _).mp (nx _)
    · rw [Pi.smul_apply,norm_smul,hc,nx,one_mul]
    · rw [map_smul,Pi.smul_apply,norm_smul,hc,nt,one_mul]
  refine ⟨⟨_,hp⟩,?_⟩
  funext j
  simp only [extract,vecMulVec_apply,Pi.star_apply,Complex.star_def,left,flip,feature,
    Pi.smul_apply,smul_eq_mul,map_mul]
  linear_combination -(x (F.entry j).1 * conj (x (F.entry j).2)) * (phase _ |>.mp hc)

theorem extract_sum {d : ℕ} (u : Fin d → Fin n → ℂ) (p : Fin d → ℝ) :
    F.extract e (∑ i,(p i:ℂ) • vecMulVec (u i) (star (u i))) =
      ∑ i,(p i:ℂ) • F.extract e (vecMulVec (u i) (star (u i))) := by
  funext j
  simp only [extract,Finset.sum_apply,Matrix.sum_apply,Matrix.smul_apply,Pi.smul_apply]

theorem basis_span [Finite I] [Finite J] {d : ℕ} (u : Fin d → F.points)
    (hs : span ℂ (Set.range (flip F.feature ∘ u)) = ⊤) :
    span ℂ (Set.range (fun i => F.lift e (u i).val)) = LinearMap.range (F.lift e) := by
  have li : LinearIndependent ℂ (fun j i => F.feature j (u i)) :=
    span_flip_eq_top_iff_linearIndependent.mp hs
  have hi : LinearIndependent ℂ (fun j i => (u i).val j) := by
    simpa only [Function.comp_def,coord] using li.comp F.sel F.inj
  have hx : span ℂ (Set.range (fun i => (u i).val)) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.mpr hi
  change span ℂ (Set.range ((F.lift e) ∘ (fun i => (u i).val))) = _
  rw [Set.range_comp,← Submodule.map_span,hx,Submodule.map_top]

end
end SC2303.Frame

open SC2303 in

theorem schur_toroidal_frame_realization {I K J : Type} [Fintype I] [Fintype J]
    (F : Frame I K J) (hF : F.Valid) (n d : ℕ) (hd : 0 < d)
    (hj : Fintype.card J = d) (e : Fin n ≃ I ⊕ K) :
    ∃ C : Matrix (Fin n) (Fin n) ℂ, (C.PosSemidef ∧ ∀ i,C i i = 1) ∧
      is_toroidal C ∧ C.rank = Fintype.card I ∧ toroidal_rank C = d := by
  classical
  letI : Finite F.points := hF.1
  obtain ⟨u,p,sp,pp,tot,avoid⟩ := schur_finite_feature_ensemble d hd hj (flip F.feature)
    (span_flip_eq_top_iff_linearIndependent.mpr hF.2)
  let v i := F.lift e (u i).val
  let C := ∑ i,(p i:ℂ) • vecMulVec (v i) (star (v i))
  have nv (i j) : ‖v i j‖ = 1 := F.unimod e (u i) j
  have ps : C.PosSemidef ∧ LinearMap.range C.mulVecLin = span ℂ (Set.range v) :=
    schur_toroidal_positive_range p pp v
  have rc : LinearMap.range C.mulVecLin = LinearMap.range (F.lift e) :=
    ps.2.trans (F.basis_span e u sp)
  let L : Set ℕ := {m | ∃ (q : Fin m → ℝ) (w : Fin m → Fin n → ℂ),
      (∀ i,0 < q i) ∧ ∑ i,q i = 1 ∧ (∀ i j,‖w i j‖ = 1) ∧
        C = ∑ i,(q i:ℂ) • vecMulVec (w i) (star (w i))}
  have mem : d ∈ L := ⟨p,v,pp,tot,nv,rfl⟩
  refine ⟨C,⟨ps.1,?_⟩,⟨d,mem⟩,?_,?_⟩
  · intro j
    simp only [C,Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply,Pi.star_apply,Complex.star_def,
      smul_eq_mul,fun i => (phase _).mp (nv i j),mul_one,← Complex.ofReal_sum,tot,Complex.ofReal_one]
  · rw [Matrix.rank,rc,LinearMap.finrank_range_of_inj (F.inject e),finrank_pi]
  change sInf L = d
  refine le_antisymm (Nat.sInf_le mem) (le_csInf ⟨d,mem⟩ ?_)
  rintro m ⟨q,w,pq,_,nw,eq⟩
  by_contra! h
  have sw : span ℂ (Set.range w) = LinearMap.range (F.lift e) := by
    rw [← rc,eq]
    exact (schur_toroidal_positive_range q pq w).2.symm
  have at_w (i) := F.normalize e (w i) (nw i)
    (show w i ∈ LinearMap.range (F.lift e) by rw [← sw]; exact subset_span (Set.mem_range_self _))
  choose y hy using at_w
  apply avoid m y h
  have a : F.extract e C = ∑ i,(p i:ℂ) • flip F.feature (u i) := by
    unfold C; rw [F.extract_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    funext j
    simp only [Frame.extract,vecMulVec_apply,v,Pi.star_apply,Complex.star_def,Frame.left,flip,Frame.feature]
  rw [← a,eq,F.extract_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [hy]
    exact smul_mem _ _ (subset_span (Set.mem_range_self i))
