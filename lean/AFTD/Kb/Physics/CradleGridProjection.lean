import AFTD.Prelude
import AFTD.Kb.Physics.CradleDyadicPolynomialStability

/-!
# cradle_grid_projection

Topic: classical_mechanics   Node: 7e96bfdb57f0

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

For a finite real grid with nonnegative weights, every real polynomial has a correction of degree strictly below d whose subtraction makes it orthogonal to all polynomials of degree below d. The correction can also be zero.
-/

theorem cradle_grid_projection {n d : ℕ} (x z : Fin (n+1) → ℝ) (hz : ∀ i, 0 ≤ z i)
    (p : Polynomial ℝ) :
    ∃ f : Polynomial ℝ, (f = 0 ∨ f.natDegree < d) ∧ CradleScale.ort x z (p-f) d := by
  classical
  let evalLin : ℝ → Polynomial ℝ →ₗ[ℝ] ℝ := fun r =>
    { toFun := fun q => Polynomial.eval r q
      map_add' := by intro a b; simp
      map_smul' := by intro c a; simp }
  let sqrtz : Fin (n+1) → ℝ := fun i => Real.sqrt (z i)
  let V := Polynomial.degreeLT ℝ d
  let toE : (Fin (n+1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n+1)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (n+1) → ℝ)).symm.toLinearMap
  let L : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (n+1)) :=
    toE.comp (LinearMap.pi fun i => sqrtz i • ((evalLin (x i)).comp V.subtype))
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin (n+1))) := LinearMap.range L
  haveI : K.HasOrthogonalProjection := inferInstance
  let y : EuclideanSpace ℝ (Fin (n+1)) :=
    WithLp.toLp 2 (fun i => sqrtz i * (Polynomial.eval (x i) p))
  let v : K := K.orthogonalProjectionOnto y
  have hvmem : (v : EuclideanSpace ℝ (Fin (n+1))) ∈ K := v.property
  obtain ⟨q, hq⟩ := LinearMap.mem_range.mp hvmem
  let f : Polynomial ℝ := (q : Polynomial ℝ)
  have hf_mem : f ∈ V := q.property
  have hf_cond : f = 0 ∨ f.natDegree < d := by
    by_cases hf0 : f = 0
    · exact Or.inl hf0
    · exact Or.inr ((Polynomial.natDegree_lt_iff_degree_lt hf0).mpr
        (Polynomial.mem_degreeLT.mp hf_mem))
  refine ⟨f, hf_cond, ?_⟩
  intro g hgdeg
  by_cases hg0 : g = 0
  · subst g
    simp [CradleScale.proj]
  · have hgVmem : g ∈ V := by
      apply Polynomial.mem_degreeLT.mpr
      exact (Polynomial.natDegree_lt_iff_degree_lt hg0).mp hgdeg
    let gV : V := ⟨g, hgVmem⟩
    have hLg_mem : L gV ∈ K := ⟨gV, rfl⟩
    have hdiff : y - K.starProjection y ∈ Kᗮ :=
      Submodule.sub_starProjection_mem_orthogonal y
    have hint := (Submodule.mem_orthogonal K (y - K.starProjection y)).mp
      hdiff (L gV) hLg_mem
    have hstar : K.starProjection y = (v : EuclideanSpace ℝ (Fin (n+1))) := by
      exact (Submodule.coe_orthogonalProjectionOnto_apply K y).symm
    have hv_eq_Lq : (v : EuclideanSpace ℝ (Fin (n+1))) = L q := hq.symm
    have hL_coord (r : V) (i : Fin (n+1)) :
        (L r).ofLp i = sqrtz i * Polynomial.eval (x i) (r : Polynomial ℝ) := by
      simp only [L, toE, LinearMap.comp_apply, LinearMap.pi_apply,
        LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
        WithLp.linearEquiv_symm_apply, WithLp.ofLp_toLp, Pi.smul_apply, evalLin]
      rfl
    have hy_coord (i : Fin (n+1)) :
        y.ofLp i = sqrtz i * Polynomial.eval (x i) p := by
      simp [y]
    have hproj_eq : inner ℝ (L gV) (y - K.starProjection y) =
        ∑ i, z i * (Polynomial.eval (x i) (p - f)) *
          Polynomial.eval (x i) g := by
      rw [hstar, hv_eq_Lq]
      simp only [PiLp.inner_apply, inner_sub_right]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hL_coord gV i, hy_coord i, hL_coord q i]
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
      have hsq : sqrtz i * sqrtz i = z i := by
        simp only [sqrtz]
        rw [← sq]
        exact Real.sq_sqrt (hz i)
      have hgVal : (gV : Polynomial ℝ) = g := rfl
      have hfVal : f = (q : Polynomial ℝ) := rfl
      rw [hgVal, hfVal, Polynomial.eval_sub]
      calc
        sqrtz i * Polynomial.eval (x i) p * (sqrtz i * Polynomial.eval (x i) g) -
            sqrtz i * Polynomial.eval (x i) ↑q * (sqrtz i * Polynomial.eval (x i) g)
            = (sqrtz i)^2 * (Polynomial.eval (x i) p - Polynomial.eval (x i) ↑q) *
                Polynomial.eval (x i) g := by
              ring
        _ = z i * (Polynomial.eval (x i) p - Polynomial.eval (x i) ↑q) *
              Polynomial.eval (x i) g := by
          congr 2
          dsimp [sqrtz]
          exact Real.sq_sqrt (hz i)
    rw [CradleScale.proj]
    rw [← hproj_eq, hint]
