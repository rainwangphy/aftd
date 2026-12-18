import AFTD.Prelude
import AFTD.Kb.Tcs.IsRegularPentagon

/-!
# is_regular_pentagon_norm_eq

Topic: combinatorics   Node: 1bff45c1b500

Provenance: helper lemma. folklore

Given d : ℕ and a map a : Fin 5 → EuclideanSpace ℝ (Fin d) satisfying is_regular_pentagon d a, there exists r > 0 such that for every k : Fin 5, ‖a k‖ = r.
-/

lemma is_regular_pentagon_norm_eq_aux {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u v : F) (θ : ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    ‖Real.cos θ • u + Real.sin θ • v‖ = 1 := by
  have h_sq : ‖Real.cos θ • u + Real.sin θ • v‖ ^ 2 = 1 := by
    rw [norm_add_sq_real]
    rw [real_inner_smul_left, real_inner_smul_right, huv]
    rw [norm_smul, norm_smul, hu, hv, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [sq_abs, sq_abs]
    ring_nf
    exact Real.cos_sq_add_sin_sq θ
  have h_nn := norm_nonneg (Real.cos θ • u + Real.sin θ • v)
  nlinarith

/-- Every vertex of a regular pentagon centered at the origin in Euclidean space has the same strictly positive Euclidean norm. -/
theorem is_regular_pentagon_norm_eq (d : ℕ) (a : Fin 5 → EuclideanSpace ℝ (Fin d))
    (h : is_regular_pentagon d a) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : Fin 5, ‖a k‖ = r := by
  rcases h with ⟨u, v, r, θ₀, hr, hu, hv, huv, ha⟩
  refine ⟨r, hr, fun k => ?_⟩
  rw [ha k]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  rw [is_regular_pentagon_norm_eq_aux u v _ hu hv huv]
  exact mul_one r
