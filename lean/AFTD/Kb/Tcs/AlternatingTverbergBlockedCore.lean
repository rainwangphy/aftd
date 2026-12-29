import AFTD.Prelude

/-!
# alternating_tverberg_blocked_core

Topic: combinatorics   Node: c5e28d956c40

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

In dimension d take d+1 affine tests summing to −1. If qᵢ is nonnegative on all tests except possibly i, the convex hull of the qᵢ contains every point nonpositive on all tests.
-/

set_option maxHeartbeats 3000000

/-- In dimension d take d+1 affine tests summing to −1. If qᵢ is nonnegative on all tests except possibly i, the convex hull of the qᵢ contains every point nonpositive on all tests. -/
theorem alternating_tverberg_blocked_core {d : ℕ}
    (L : Fin (d+1) → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin (d+1) → ℝ)
    (hs : ∀ x, (∑ i, (L i x - b i)) = -1)
    (q : Fin (d+1) → Fin d → ℝ) (hq : ∀ i j, j ≠ i → b j ≤ L j (q i))
    (y : Fin d → ℝ) (hy : ∀ i, L i y ≤ b i) :
    y ∈ convexHull ℝ (Set.range q) := by
  classical
  let f (x : Fin d → ℝ) (i) := L i x - b i
  let F (a : Fin (d+1) → ℝ) (x : Fin d → ℝ) := ∑ i, a i * f x i
  have ext (a : Fin (d+1) → ℝ) (G : (Fin d → ℝ) →L[ℝ] ℝ)
      (hz : F a 0 = 0) (hb : ∀ i : Fin d, F a (Pi.single i 1) = G (Pi.single i 1)) :
      ∀ x, F a x = G x := by
    let B : (Fin d → ℝ) →L[ℝ] ℝ := ∑ i, a i • L i
    have he (x) : F a x = B x := by
      have h : (∑ i, a i * b i) = 0 := by
        simpa [F,f,Finset.sum_neg_distrib] using hz
      simp [B,F,f,mul_sub,Finset.sum_sub_distrib,h]
    have eq (i : Fin d) : B (Pi.single i 1) = G (Pi.single i 1) := (he _).symm.trans (hb i)
    intro x
    have hx : ∑ i, x i • (Pi.single i (1:ℝ) : Fin d → ℝ) = x := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    rw [he,← hx,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,eq]
  let U : Fin (d+1) → Fin d → ℝ := Fin.cons 0 (fun i => Pi.single i 1)
  let A : (Fin (d+1) → ℝ) →ₗ[ℝ] (Fin (d+1) → ℝ) :=
    { toFun := fun a j => F a (U j)
      map_add' := by
        intro a b
        funext j
        change (∑ i, (a i + b i) * f (U j) i) = F a (U j) + F b (U j)
        simp only [F, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        funext j
        change (∑ i, (r * a i) * f (U j) i) = r * F a (U j)
        simp only [F, Finset.mul_sum, mul_assoc] }
  have eval (a : Fin (d+1) → ℝ) (G : (Fin d → ℝ) →L[ℝ] ℝ) (he : A a = fun j => G (U j)) :
      ∀ x, F a x = G x := by
    apply ext a G
    · have h : F a (U 0) = G (U 0) := congrFun he 0
      simpa [U] using h
    · intro i
      have h : F a (U i.succ) = G (U i.succ) := congrFun he i.succ
      simpa [U] using h
  have upper (a : Fin (d+1) → ℝ) (i : Fin (d+1)) (hi : ∀ j, a i ≤ a j) : -a i ≤ F a (q i) := by
    have h : 0 ≤ ∑ j, (a j - a i) * f (q i) j := by
      apply Finset.sum_nonneg
      intro j _
      by_cases e : j=i
      · simp [e]
      · exact mul_nonneg (sub_nonneg.mpr (hi j)) (sub_nonneg.mpr (hq i j e))
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum] at h
    change 0 ≤ F a (q i) - a i * (∑ j, (L j (q i) - b j)) at h
    rw [hs] at h
    linarith
  have pos (a : Fin (d+1) → ℝ) (h : A a = 0) : ∀ i, 0 ≤ a i := by
    obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image a Finset.univ_nonempty
    have hle := upper a j (fun i => hj i (Finset.mem_univ _))
    rw [eval a 0 (by exact h)] at hle
    intro i
    apply le_trans _ (hj i (Finset.mem_univ _))
    simpa using hle
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    ext i
    have hn := pos (-a) (by rw [map_neg,ha,neg_zero]) i
    change 0 ≤ -(a i) at hn
    exact le_antisymm (neg_nonneg.mp hn) (pos a ha i)
  by_contra bad
  obtain ⟨G,u,low,high⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((Set.finite_range q).isCompact_convexHull ℝ).isClosed bad
  obtain ⟨a,ha⟩ := LinearMap.injective_iff_surjective.mp inj (fun j => G (U j))
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image a Finset.univ_nonempty
  have hle := upper a i (fun j => hi j (Finset.mem_univ _))
  have hge : (∑ j, a j * f y j) ≤ ∑ j, a i * f y j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonpos_right (hi j (Finset.mem_univ _))
      (sub_nonpos.mpr (hy j))
  rw [← Finset.mul_sum] at hge
  change F a y ≤ a i * (∑ j, (L j y - b j)) at hge
  rw [hs,eval a G ha] at hge
  rw [eval a G ha] at hle
  linarith [low (q i) (subset_convexHull ℝ _ (Set.mem_range_self i))]
