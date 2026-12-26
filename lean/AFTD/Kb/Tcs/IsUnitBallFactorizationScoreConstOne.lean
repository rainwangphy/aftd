import AFTD.Prelude

/-!
# is_unit_ball_factorization_score_const_one

Topic: algorithms   Node: 965caeeffa1f

Provenance: helper lemma. arXiv:2612.40672, Sec. 3.1

Sanity lemma: the constant all-ones matrix on permutations is a unit-ball factorization score.
-/

open scoped Classical in
/-- The all-ones matrix is a unit-ball factorization score matrix. -/
theorem is_unit_ball_factorization_score_const_one (n : ℕ) :
    ∃ (k : ℕ) (u v : Equiv.Perm (Fin n) → EuclideanSpace ℝ (Fin k)),
      (∀ π, ‖u π‖ ≤ 1) ∧ (∀ σ, ‖v σ‖ ≤ 1) ∧
      ∀ π σ, (1 : ℝ) = @inner ℝ (EuclideanSpace ℝ (Fin k)) _ (u π) (v σ) := by
  refine ⟨1, fun _ => EuclideanSpace.single 0 1, fun _ => EuclideanSpace.single 0 1, ?_⟩
  have h_norm : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
    rw [@PiLp.norm_single 2 (Fin 1) (fun _ => ℝ) _ _ _ _ 0 1, norm_one]
  have h_inner : @inner ℝ (EuclideanSpace ℝ (Fin 1)) _
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1 :=
    inner_self_eq_one_of_norm_eq_one h_norm
  refine ⟨fun _ => by rw [h_norm], fun _ => by rw [h_norm], fun _ _ => h_inner.symm⟩
