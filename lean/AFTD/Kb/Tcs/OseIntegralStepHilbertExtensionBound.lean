import AFTD.Prelude
import AFTD.Kb.Tcs.OseIntegerStepTriangleDiameterBound
import AFTD.Kb.Tcs.OneStronglyEuclideanUnionTwoSetsDistortion
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.IsOneStronglyEuclidean
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# ose_integral_step_hilbert_extension_bound

Topic: algorithms   Node: d912cbf0dddd

Provenance: original. Related work: OP-1304, arXiv:2611.08546, sections 2–4. Related integral-point geometry: arXiv:2606.26311. The hypotheses permit a different Euclidean realization for each probe.

Fix universes u and v. For each positive natural j there is a positive natural C such that for each positive natural M there exists L in the nonnegative reals with 1≤L and (L:ℝ)^j≤(C:ℝ)*(M:ℝ)^(j+1). For every metric X in universe u assume every distance equals a natural number and for every ordered a≠b there exists x in X with 0<dist(a,x)≤M and dist(a,b)=dist(a,x)+dist(x,b). For every one-strongly Euclidean subset U of X, every complete real inner product space F in universe v, every nonnegative real K and map f:U→F satisfying LipschitzWith K f, there exists g:X→F satisfying LipschitzWith (L*K) g and g(u)=f(u) for every u in U.
-/

open scoped NNReal
open EuclideanGeometry
private theorem ose_line_from_long_pair {X : Type*} [MetricSpace X]
    (U : Set X) (hU : IsOneStronglyEuclidean U) (a b : X) (ha : a ∈ U) (hb : b ∈ U)
    (hab : a ≠ b) (htr : ∀ u : U, dist u.val b < dist u.val a + dist a b →
      dist u.val a < dist u.val b + dist a b → dist a b < dist u.val a + dist u.val b → False) :
    ∃ f : U → ℝ, Isometry f := by
  classical
  obtain ⟨H,_,_,_,g,hg⟩ := hU a
  let f (x : U) := g ⟨x.val,Or.inl x.property⟩
  let A : U := ⟨a,ha⟩
  let B : U := ⟨b,hb⟩
  have hd (x y : U) : dist (f x) (f y) = dist x.val y.val := hg.dist_eq _ _
  have hne : f A ≠ f B := dist_pos.mp (by rw [hd]; exact dist_pos.mpr hab)
  have hrep (u : U) : ∃ t : ℝ, AffineMap.lineMap (f A) (f B) t = f u := by
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    have hcol : Collinear ℝ ({f A,f B,f u} : Set H) := by
      by_contra h
      have n1 : ¬ Wbtw ℝ (f u) (f A) (f B) := fun w => h (by
        rw [show ({f A,f B,f u} : Set H) = {f u,f A,f B} by ext; simp; tauto]
        exact w.collinear)
      have n2 : ¬ Wbtw ℝ (f u) (f B) (f A) := fun w => h (by
        rw [show ({f A,f B,f u} : Set H) = {f u,f B,f A} by ext; simp; tauto]
        exact w.collinear)
      have n3 : ¬ Wbtw ℝ (f A) (f u) (f B) := fun w => h (by
        rw [show ({f A,f B,f u} : Set H) = {f A,f u,f B} by ext; simp; tauto]
        exact w.collinear)
      have t1 := dist_lt_dist_add_dist_iff.mpr n1
      have t2 := dist_lt_dist_add_dist_iff.mpr n2
      have t3 := dist_lt_dist_add_dist_iff.mpr n3
      simp only [hd] at t1 t2 t3
      exact htr u t1
        (by simpa only [dist_comm B.val A.val] using t2)
        (by simpa only [dist_comm A.val u.val] using t3)
    exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne
  choose t ht using hrep
  refine ⟨fun u => t u * dist (f A) (f B), isometry_iff_dist_eq.mpr ?_⟩
  intro x y
  have h := dist_lineMap_lineMap (f A) (f B) (t x) (t y)
  rw [ht,ht,hd] at h
  rw [Real.dist_eq, ←sub_mul,abs_mul,abs_of_nonneg (dist_nonneg : 0 ≤ dist (f A) (f B))]
  simpa only [Subtype.dist_eq,Real.dist_eq] using h.symm

theorem ose_integral_step_hilbert_extension_bound.{u,v} (j : ℕ) (hj : 0<j) :
    ∃ C : ℕ, 0<C ∧ ∀ M : ℕ, 0<M → ∃ L : ℝ≥0, 1≤L ∧ (L:ℝ)^j ≤ (C:ℝ)*(M:ℝ)^(j+1) ∧
      ∀ {X : Type u} [MetricSpace X], (∀ x y : X, ∃ n : ℕ, dist x y = n) →
      (∀ a b : X, a ≠ b → ∃ x, 0<dist a x ∧ dist a x≤M ∧ dist a b=dist a x+dist x b) →
      ∀ U : Set X, IsOneStronglyEuclidean U → ∀ {F : Type v} [NormedAddCommGroup F]
        [InnerProductSpace ℝ F] [CompleteSpace F] (K : ℝ≥0) (f : U → F), LipschitzWith K f →
        ∃ g : X → F, LipschitzWith (L*K) g ∧ ∀ u : U, g u = f u := by
  classical
  obtain ⟨C,hC,htri⟩ := ose_integer_step_triangle_diameter_bound.{u} j
  refine ⟨C,hC,?_⟩
  intro M hm
  let L : ℝ≥0 := ⟨((C:ℝ)*(M:ℝ)^(j+1))^((j:ℝ)⁻¹), by positivity⟩
  have hLpow : (L:ℝ)^j = C*(M:ℝ)^(j+1) :=
    Real.rpow_inv_natCast_pow (by positivity) hj.ne'
  have hL : 1≤L := by
    change (1:ℝ) ≤ ((C:ℝ)*(M:ℝ)^(j+1))^((j:ℝ)⁻¹)
    apply Real.one_le_rpow _ (by positivity)
    exact_mod_cast (show 1≤C*M^(j+1) from Nat.succ_le_of_lt (by positivity))
  refine ⟨L,hL,hLpow.le,?_⟩
  intro X _ hint hstep U hU F _ _ _ K f hf
  by_cases hsmall : ∀ a ∈ U, ∀ b ∈ U, dist a b ≤ (L:ℝ)
  · rcases Set.eq_empty_or_nonempty U with rfl|⟨a,ha⟩
    · exact ⟨fun _ => 0,(LipschitzWith.const _).weaken zero_le,fun u => u.property.elim⟩
    let r (x : X) : U := if h : x ∈ U then ⟨x,h⟩ else ⟨a,ha⟩
    have hr : LipschitzWith L r := LipschitzWith.of_dist_le_mul (by
      intro x y
      by_cases he : r x = r y
      · rw [he,dist_self]; positivity
      · have hxy : x ≠ y := fun e => he (congrArg r e)
        obtain ⟨n,hn⟩ := hint x y
        have hp : (0:ℝ)<n := hn ▸ dist_pos.mpr hxy
        have h1 : (1:ℝ)≤dist x y := by
          rw [hn]
          exact_mod_cast (show 1≤n from Nat.succ_le_of_lt (by exact_mod_cast hp))
        exact (hsmall _ (r x).property _ (r y).property).trans (le_mul_of_one_le_right L.2 h1))
    exact ⟨f ∘ r,by simpa [mul_comm] using hf.comp hr,fun u => by simp [Function.comp,r,u.property]⟩
  · push Not at hsmall
    obtain ⟨a,ha,b,hb,hlong⟩ := hsmall
    have hab : a ≠ b := dist_pos.mp (lt_of_le_of_lt L.2 hlong)
    obtain ⟨t,ht⟩ := ose_line_from_long_pair U hU a b ha hb hab (by
      intro u ht₁ ht₂ ht₃
      have hbound := htri U hU hint M hm hstep a ha b hb u u.property ht₃ ht₂ ht₁
      rw [←hLpow] at hbound
      exact (not_le_of_gt ((pow_lt_pow_left₀ hlong L.2 hj.ne'))) hbound)
    let t₀ (x : X) := if h : x ∈ U then t ⟨x,h⟩ else 0
    have h0 : LipschitzOnWith 1 t₀ U := LipschitzOnWith.of_dist_le_mul (by
      intro x hx y hy
      simpa [t₀,hx,hy,Subtype.dist_eq] using (ht.dist_eq (⟨x,hx⟩ : U) ⟨y,hy⟩).le)
    obtain ⟨T,hT,hT₀⟩ := h0.extend_real
    let S : Set (ℝ × F) := Set.range (fun u : U => (t u,f u))
    have hrel : ∀ q ∈ S, ∀ r ∈ S, ‖q.2-r.2‖ ≤ K*‖q.1-r.1‖ := by
      rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
      simpa only [←dist_eq_norm,ht.dist_eq] using hf.dist_le_mul u v
    obtain ⟨G,hG,hLip⟩ := ose_kirszbraun (K : ℝ) K.2 S hrel
    refine ⟨G ∘ T,?_,?_⟩
    · have hL' : LipschitzWith K G := LipschitzWith.of_dist_le_mul (by simpa only [dist_eq_norm] using hLip)
      exact (show LipschitzWith K (G ∘ T) by simpa using hL'.comp hT).weaken (le_mul_of_one_le_left (by positivity) hL)
    · intro u
      have eqt := (hT₀ u.property).symm
      change T u = t₀ u at eqt
      rw [Function.comp_apply,eqt,show t₀ u = t u by simp [t₀,u.property]]
      exact hG _ ⟨u,rfl⟩
