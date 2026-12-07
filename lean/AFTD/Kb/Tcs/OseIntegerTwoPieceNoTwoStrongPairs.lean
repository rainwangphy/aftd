import AFTD.Prelude
import AFTD.Kb.Tcs.IsOneStronglyEuclidean
import AFTD.Kb.Tcs.IsTwoStronglyEuclidean
import AFTD.Kb.Tcs.OseFiniteIntegralOneStrongReduction
import AFTD.Kb.Tcs.OseQuadInequality

/-!
# ose_integer_two_piece_no_two_strong_pairs

Topic: algorithms   Node: 1c475d72b951

Provenance: original. Related work: OP-1304 and arXiv:2611.08546, §§1–2. The source proves the logarithmic distortion bound for covers by two-strong subsets.

For every natural m with 2≤m, there are a metric space Y in Type and an equivalence e : (Bool × Fin m) ≃ Y. Every distance in Y equals the real cast of a natural number. For each t : Bool the image under e of the set of pairs x with x.1=t is one-strongly Euclidean in Y. Every subset U of Y with IsTwoStronglyEuclidean U is subsingleton, meaning any two of its points are equal.
-/

namespace OSERefine
@[ext] private structure Vertex (m : ℕ) where
  side : Bool
  label : Fin m
  deriving DecidableEq

private theorem simplices (m : ℕ) (hm : 2≤ m) :
    ∃ (M : MetricSpace (Vertex m)) (A R : ℝ), letI := M
      0<R ∧ A^2=2*(m:ℝ)^2 ∧ R^2=(m:ℝ)*((m:ℝ)-1) ∧
      (∀ (t : Bool) (i j : Fin m), i≠j → dist (Vertex.mk t i) (Vertex.mk t j)=A) ∧
      (∀ (t s : Bool) (i j : Fin m), t≠s → dist (Vertex.mk t i) (Vertex.mk s j)=R) ∧
      ∀ t : Bool,IsOneStronglyEuclidean ({x : Vertex m | x.side=t}) := by
  classical
  let Z := Vertex m
  let E := EuclideanSpace ℝ (Fin m)
  let v (i : Fin m) : E := WithLp.toLp 2 (fun j => if j=i then (m:ℝ)-1 else -1)
  let A := Real.sqrt (2*(m:ℝ)^2)
  let R := Real.sqrt ((m:ℝ)*((m:ℝ)-1))
  have hm' : (2:ℝ)≤ m := by exact_mod_cast hm
  have hmr : (0:ℝ)< m := by linarith
  have hApos : 0<A := Real.sqrt_pos.mpr (by positivity)
  have hRpos : 0<R := Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  have hA : A^2=2*(m:ℝ)^2 := Real.sq_sqrt (by positivity)
  have hR : R^2=(m:ℝ)*((m:ℝ)-1) := Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))
  have hRA : R≤A := (sq_le_sq₀ hRpos.le hApos.le).mp (by rw [hR,hA]; nlinarith [sq_nonneg (m:ℝ)])
  have hAR : A≤2*R := (sq_le_sq₀ hApos.le (by positivity)).mp (by
    rw [mul_pow,hA,hR]; nlinarith [mul_nonneg (by linarith : 0≤(m:ℝ)-2) hmr.le])
  have hv0 (i : Fin m) : dist (v i) 0=R := by
    apply (sq_eq_sq₀ dist_nonneg hRpos.le).mp
    rw [EuclideanSpace.dist_sq_eq,hR]
    change (∑ j, dist (if j=i then (m:ℝ)-1 else -1) (0:ℝ)^2) = _
    have hh (j : Fin m) : dist (if j=i then (m:ℝ)-1 else -1) (0:ℝ)^2 =
        (if j=i then (m:ℝ)^2-2*m else 0)+1 := by
      simp only [Real.dist_eq,sub_zero,sq_abs]; split_ifs <;> ring
    simp_rw [hh]; simp [Finset.sum_add_distrib] <;> ring
  have hv (i j : Fin m) (h : i≠j) : dist (v i) (v j)=A := by
    apply (sq_eq_sq₀ dist_nonneg hApos.le).mp
    rw [EuclideanSpace.dist_sq_eq,hA]
    change (∑ a,dist (if a=i then (m:ℝ)-1 else -1) (if a=j then (m:ℝ)-1 else -1)^2)=_
    have hh (a : Fin m) : dist (if a=i then (m:ℝ)-1 else -1) (if a=j then (m:ℝ)-1 else -1)^2 =
        (if a=i then (m:ℝ)^2 else 0)+(if a=j then (m:ℝ)^2 else 0) := by
      simp only [Real.dist_eq,sq_abs]; split_ifs <;> first | contradiction | subst_vars; contradiction | ring
    simp_rw [hh]; simp [Finset.sum_add_distrib] <;> ring
  let d (x y : Z) := if x=y then 0 else if x.side=y.side then A else R
  have lo (x y : Z) (h : x≠y) : R≤d x y := by dsimp [d]; split_ifs <;> first | contradiction | assumption | rfl
  have hi (x y : Z) : d x y≤A := by dsimp [d]; split_ifs <;> first | exact hApos.le | exact hRA | rfl
  let M : MetricSpace Z := {
    dist := d
    dist_self := by intro; simp [d]
    dist_comm := by intro; intro; simp [d,eq_comm]
    dist_triangle := by
      intro x y z; by_cases h : x=y
      · subst y; simp [d]
      by_cases h' : y=z
      · subst z; simp [d]
      linarith [lo x y h,lo y z h',hi x z]
    eq_of_dist_eq_zero := by
      intro x y h; by_contra ne; linarith [lo x y ne] }
  letI : MetricSpace Z := M
  have within (t : Bool) (i j : Fin m) (h : i≠j) : dist (Vertex.mk t i) (Vertex.mk t j)=A := by
    have hne : Vertex.mk t i ≠ Vertex.mk t j := fun e => h (congrArg Vertex.label e)
    change d _ _ = _; simp [d,hne]
  have cross (t s : Bool) (i j : Fin m) (h : t≠s) : dist (Vertex.mk t i) (Vertex.mk s j)=R := by
    have hne : Vertex.mk t i ≠ Vertex.mk s j := fun e => h (congrArg Vertex.side e)
    change d _ _ = _; simp [d,hne,h]
  refine ⟨M,A,R,hRpos,hA,hR,within,cross,?_⟩
  intro t z
  let S : Set Z := {x | x.side=t} ∪ {z}
  let f (a : S) := if a.val.side=t then v a.val.label else 0
  have off (a : S) (h : a.val.side≠t) : a.val=z := a.property.resolve_left h
  refine ⟨E,inferInstance,inferInstance,inferInstance,f,isometry_iff_dist_eq.mpr ?_⟩
  intro x y
  change dist (f x) (f y)=d x.val y.val
  by_cases hx : x.val.side=t <;> by_cases hy : y.val.side=t
  · by_cases he : x.val=y.val
    · rw [Subtype.ext he]; simp [d]; exact dist_self (f y)
    have hn : x.val.label≠y.val.label := fun e => he (Vertex.ext (hx.trans hy.symm) e)
    simp [f,hx,hy,d,he,hv _ _ hn]
  · have hs : x.val.side≠y.val.side := fun h => hy (h.symm.trans hx)
    have hn : x.val≠y.val := fun e => hs (congrArg Vertex.side e)
    simp [f,hx,hy,Ne.symm hy,d,hn,hs,hv0]
  · have hs : x.val.side≠y.val.side := fun h => hx (h.trans hy)
    have hn : x.val≠y.val := fun e => hs (congrArg Vertex.side e)
    simp [f,hx,hy,d,hn,hs,dist_comm (0:E),hv0]
  · have he : x.val=y.val := (off x hx).trans (off y hy).symm
    rw [Subtype.ext he]; simp [d]; exact dist_self (f y)

private theorem subsingleton_of_gap {Y : Type} [MetricSpace Y] (m : ℕ) [Nontrivial (Fin m)]
    (e : Bool × Fin m ≃ Y) (L R : ℝ) (hL : 0≤L) (gap : 2*R^2<L^2)
    (within : ∀ t i j,i≠j → L≤dist (e (t,i)) (e (t,j)))
    (cross : ∀ t s i j,t≠s → dist (e (t,i)) (e (s,j))≤R)
    (U : Set Y) (hU : IsTwoStronglyEuclidean U) : U.Subsingleton := by
  have bad (S : Set Y) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (F : S → H) (hF : Isometry F) (t s : Bool) (ht : t≠s) (i j l r : Fin m) (hij : i≠j) (hlr : l≠r)
      (h1 : e (t,i) ∈ S) (h2 : e (t,j) ∈ S) (h3 : e (s,l) ∈ S) (h4 : e (s,r) ∈ S) : False := by
    have h := ose_quad_inequality H (F ⟨_,h1⟩) (F ⟨_,h3⟩) (F ⟨_,h4⟩) (F ⟨_,h2⟩)
    simp only [hF.dist_eq,Subtype.dist_eq] at h
    have h1' := pow_le_pow_left₀ hL (within t i j hij) 2
    have h2' := pow_le_pow_left₀ hL (within s l r hlr) 2
    have h3' := pow_le_pow_left₀ dist_nonneg (cross t s i l ht) 2
    have h4' := pow_le_pow_left₀ dist_nonneg (cross t s i r ht) 2
    have h5' := pow_le_pow_left₀ dist_nonneg (cross s t l j ht.symm) 2
    have h6' := pow_le_pow_left₀ dist_nonneg (cross s t r j ht.symm) 2
    linarith
  intro x hx y hy
  obtain ⟨⟨t,i⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨s,j⟩,rfl⟩ := e.surjective y
  by_cases ht : t=s
  · subst s
    by_contra ne
    have hij : i≠j := fun ij => ne (ij ▸ rfl)
    obtain ⟨l,r,hlr⟩ := exists_pair_ne (Fin m)
    obtain ⟨H,_,_,_,F,hF⟩ := hU (e (!t,l)) (e (!t,r))
    exact bad _ H F hF t (!t) (by cases t <;> decide) i j l r hij hlr
      (Or.inl hx) (Or.inl hy) (Or.inr (by simp)) (Or.inr (by simp))
  · obtain ⟨i',hi'⟩ := exists_ne i
    obtain ⟨j',hj'⟩ := exists_ne j
    obtain ⟨H,_,_,_,F,hF⟩ := hU (e (t,i')) (e (s,j'))
    exact False.elim (bad _ H F hF t s ht i i' j j' hi'.symm hj'.symm
      (Or.inl hx) (Or.inr (by simp)) (Or.inl hy) (Or.inr (by simp)))
end OSERefine

theorem ose_integer_two_piece_no_two_strong_pairs (m : ℕ) (hm : 2≤ m) :
    ∃ (Y : Type) (_ : MetricSpace Y) (e : Bool × Fin m ≃ Y),
      (∀ x y : Y,∃ n : ℕ,dist x y=n) ∧
      (∀ t : Bool,IsOneStronglyEuclidean (e '' {x : Bool × Fin m | x.1=t})) ∧
      ∀ U : Set Y,IsTwoStronglyEuclidean U → U.Subsingleton := by
  classical
  letI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  let Z := OSERefine.Vertex m
  let g : Bool × Fin m ≃ Z := ⟨fun p => ⟨p.1,p.2⟩,fun x => (x.side,x.label),fun _ => rfl,fun _ => rfl⟩
  letI : Fintype Z := Fintype.ofEquiv _ g
  obtain ⟨M,A,R,hR,hA,hR2,within,cross,hstrong⟩ := OSERefine.simplices m hm
  letI : MetricSpace Z := M
  let ε : ℝ := 1/(4*m)
  have hm' : (2:ℝ)≤ m := by exact_mod_cast hm
  have hp : (0:ℝ)< m := by linarith
  have he : 0<ε := by dsimp [ε]; positivity
  have he' : ε≤1 := by dsimp [ε]; rw [div_le_iff₀ (by positivity)]; linarith
  have hem : ε*(m:ℝ)=1/4 := by dsimp [ε]; field_simp <;> ring
  have gap : 2*((1+ε)*R)^2<A^2 := by
    have ha : (1+ε)^2≤1+3*ε := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he')]
    have hh := mul_le_mul_of_nonneg_right ha (sq_nonneg R)
    rw [mul_pow,hA]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh (by norm_num))
    rw [hR2]
    have eq : 2*((1+3*ε)*((m:ℝ)*(m-1)))=2*((m:ℝ)*(m-1))+(3/2)*(m-1) := by
      linear_combination 6*((m:ℝ)-1)*hem
    rw [eq]; nlinarith
  obtain ⟨Y,MY,I,f,N,hN,hint,hd,hkeep⟩ := ose_finite_integral_one_strong_reduction Z ε he
  let e := g.trans f
  have hNp : (0:ℝ)<N := by exact_mod_cast hN
  obtain ⟨i,j,hij⟩ := exists_pair_ne (Fin m)
  have hAp : 0≤A := (within false i j hij) ▸ dist_nonneg
  refine ⟨Y,MY,e,hint,?_,?_⟩
  · intro t
    have eq : e '' {x : Bool × Fin m | x.1=t} = f '' {x : Z | x.side=t} := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩; exact ⟨g x,hx,rfl⟩
      · rintro ⟨x,hx,rfl⟩; exact ⟨g.symm x,hx,rfl⟩
    rw [eq]
    exact hkeep _ (hstrong t)
  · apply OSERefine.subsingleton_of_gap m e ((N:ℝ)*A) ((N:ℝ)*(1+ε)*R) (mul_nonneg hNp.le hAp)
    · have hh := mul_lt_mul_of_pos_left gap (sq_pos_of_pos hNp)
      nlinarith only [hh]
    · intro t i j hij
      have h := (hd (g (t,i)) (g (t,j))).1
      change (N:ℝ)*dist (OSERefine.Vertex.mk t i) (OSERefine.Vertex.mk t j) ≤ _ at h
      rw [within t i j hij] at h; exact h
    · intro t s i j ht
      have h := (hd (g (t,i)) (g (s,j))).2
      change _ ≤ (N:ℝ)*(1+ε)*dist (OSERefine.Vertex.mk t i) (OSERefine.Vertex.mk s j) at h
      rw [cross t s i j ht] at h; exact h
