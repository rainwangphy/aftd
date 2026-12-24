import AFTD.Prelude

/-!
# margin_complexity

Topic: communication   Node: 377ea03e5542

Provenance: formalization of a published result. Source: arXiv:2612.35214 Section 2.2

The margin complexity mc(A) of an N × N real matrix A is the infimum over all real vector representations u_x, v_y satisfying A_{x,y} ⟨u_x, v_y⟩ ≥ 1 of the product of the maximum Euclidean norms (max_x ‖u_x‖_2) · (max_y ‖v_y‖_2).
-/

open scoped Classical RealInnerProductSpace in
/-- Margin complexity mc(A) of an N × N real matrix A. -/
noncomputable def margin_complexity (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) : ℝ := sInf {c : ℝ | ∃ (d : ℕ) (u v : Fin N → EuclideanSpace ℝ (Fin d)),
    (∀ x y, 1 ≤ A x y * @inner ℝ _ _ (u x) (v y)) ∧
    (∃ Mu Mv : ℝ, (∀ x, ‖u x‖ ≤ Mu) ∧ (∀ y, ‖v y‖ ≤ Mv) ∧ Mu * Mv ≤ c)}
