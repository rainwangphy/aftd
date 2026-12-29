import AFTD.Prelude

/-!
# alternating_tverberg_test_coordinates

Topic: combinatorics   Node: 0e266d48a4f0

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the insertion criterion on separated assignments.

With d+1 affine tests summing to −1 in dimension d and a witness passing all but each given test, every affine form is a linear combination of the tests.
-/

set_option maxHeartbeats 3000000

/-- With d+1 affine tests summing to −1 in dimension d and a witness passing all but each given test, every affine form is a linear combination of the tests. -/
theorem alternating_tverberg_test_coordinates {d : ℕ}
    (L : Fin (d+1) → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin (d+1) → ℝ)
    (hs : ∀ x, (∑ i, (L i x - b i)) = -1)
    (q : Fin (d+1) → Fin d → ℝ) (hq : ∀ i j, j ≠ i → b j ≤ L j (q i))
    (G : (Fin d → ℝ) →L[ℝ] ℝ) (u : ℝ) :
    ∃ a : Fin (d+1) → ℝ, ∀ x, (∑ i, a i * (L i x - b i)) = G x - u := by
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
  obtain ⟨a,ha⟩ := LinearMap.injective_iff_surjective.mp inj (fun j => G (U j))
  refine ⟨fun i => a i + u, fun x => ?_⟩
  simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum,hs,mul_neg_one]
  change F a x + -u = G x - u
  rw [eval a G ha]
  ring
