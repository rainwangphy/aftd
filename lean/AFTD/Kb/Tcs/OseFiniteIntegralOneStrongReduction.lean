import AFTD.Prelude
import AFTD.Kb.Tcs.OseFiniteHilbertIntegralPerturbation
import AFTD.Kb.Tcs.IsOneStronglyEuclidean

/-!
# ose_finite_integral_one_strong_reduction

Topic: algorithms   Node: 877e61d2e997

Provenance: helper lemma. OP-1304, arXiv:2611.08546 §§1–2. Related cut-cone constructions: arXiv:2512.18975. Finite approximation preserving every one-strong piece is derived here.

For every metric space X in universe u equipped with a Fintype instance and every real ε>0, there exist a metric space Y in the same universe with a Fintype instance, an equivalence f : X ≃ Y and a positive natural N. For every a,b in Y there exists a natural m with dist(a,b)=(m:ℝ). For all x,y in X, N dist(x,y) ≤ dist(f x,f y) ≤ N(1+ε)dist(x,y). For every U : Set X, IsOneStronglyEuclidean U implies the image of U under f is one-strongly Euclidean in Y.
-/

namespace OSERound
private structure IntegerCopy (X : Type*) where
  down : X

private theorem square_product {A B : Type*} [MetricSpace A] [MetricSpace B] (x y : WithLp 2 (A×B)) :
    dist x y^2 = dist x.fst y.fst^2 + dist x.snd y.snd^2 := by
  have h := WithLp.prod_dist_eq_add (p:=2) (by norm_num) x y
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two,←Real.sqrt_eq_rpow] at h
  rw [h,Real.sq_sqrt (by positivity)]
end OSERound

theorem ose_finite_integral_one_strong_reduction.{u} (X : Type u) [MetricSpace X] [Fintype X]
    (ε : ℝ) (hε : 0<ε) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : Fintype Y) (f : X ≃ Y) (N : ℕ), 0<N ∧
      (∀ a b : Y, ∃ m : ℕ,dist a b=m) ∧
      (∀ x y : X,(N:ℝ)*dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ (N:ℝ)*(1+ε)*dist x y) ∧
      ∀ U : Set X, IsOneStronglyEuclidean U → IsOneStronglyEuclidean (f '' U) := by
  classical
  obtain ⟨v,N,hN,hv⟩ := ose_finite_hilbert_integral_perturbation (X:=X) ε hε
  let E := EuclideanSpace ℝ (X ⊕ (X×X))
  let g (x : X) : WithLp 2 (X×E) := WithLp.toLp 2 (x,v x)
  have hg (x y : X) : dist (g x) (g y)^2 = dist x y^2 + dist (v x) (v y)^2 :=
    OSERound.square_product _ _
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  let Y := OSERound.IntegerCopy X
  let e : X ≃ Y := ⟨fun x => ⟨x⟩,OSERound.IntegerCopy.down,fun _ => rfl,fun _ => rfl⟩
  letI : Fintype Y := Fintype.ofEquiv X e
  let M : MetricSpace Y := {
    dist := fun a b => (N:ℝ)*dist (g a.down) (g b.down)
    dist_self := fun x => by rw [dist_self,mul_zero]
    dist_comm := fun x y => by rw [dist_comm]
    dist_triangle := fun x y z => by
      rw [←mul_add]
      exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hNr.le
    eq_of_dist_eq_zero := fun {x y} h => by
      have h' := dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hNr.ne')
      exact congrArg e (congrArg (fun z : WithLp 2 (X×E) => z.fst) h') }
  letI : MetricSpace Y := M
  refine ⟨Y,M,inferInstance,e,N,hN,?_,?_,?_⟩
  · intro a b
    obtain ⟨m,hm⟩ := (hv a.down b.down).2
    refine ⟨m,(sq_eq_sq₀ (mul_nonneg hNr.le dist_nonneg) (Nat.cast_nonneg _)).mp ?_⟩
    rw [mul_pow,hg]; exact hm
  · intro x y
    change (N:ℝ)*dist x y ≤ (N:ℝ)*dist (g x) (g y) ∧ (N:ℝ)*dist (g x) (g y) ≤ (N:ℝ)*(1+ε)*dist x y
    have hl : dist x y ≤ dist (g x) (g y) := by
      nlinarith [hg x y,sq_nonneg (dist (v x) (v y)),(dist_nonneg : 0≤dist (g x) (g y))]
    have hu : dist (g x) (g y) ≤ (1+ε)*dist x y := by
      apply (sq_le_sq₀ dist_nonneg (mul_nonneg (by linarith) dist_nonneg)).mp
      have ht := (hv x y).1
      rw [hg]
      nlinarith [mul_nonneg hε.le (sq_nonneg (dist x y)),mul_nonneg (sq_nonneg ε) (sq_nonneg (dist x y))]
    exact ⟨mul_le_mul_of_nonneg_left hl hNr.le,by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu hNr.le⟩
  · intro U hU z
    obtain ⟨H,_,_,_,F,hF⟩ := hU z.down
    let l (a : (e '' U ∪ {z} : Set Y)) : (U ∪ {z.down} : Set X) := ⟨a.val.down,by
      rcases a.property with ⟨x,hx,he⟩|he
      · rw [←he]; exact Or.inl hx
      · exact Or.inr (congrArg OSERound.IntegerCopy.down (Set.mem_singleton_iff.mp he))⟩
    let p (a : (e '' U ∪ {z} : Set Y)) : WithLp 2 (H×E) := WithLp.toLp 2 (F (l a),v a.val.down)
    refine ⟨WithLp 2 (H×E),inferInstance,inferInstance,inferInstance,fun a => (N:ℝ) • p a,
      isometry_iff_dist_eq.mpr ?_⟩
    intro a b
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hNr]
    change (N:ℝ)*dist (p a) (p b) = (N:ℝ)*dist (g a.val.down) (g b.val.down)
    congr 1
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [OSERound.square_product,hg]
    change dist (F (l a)) (F (l b))^2+_ = _
    rw [hF.dist_eq]; rfl
