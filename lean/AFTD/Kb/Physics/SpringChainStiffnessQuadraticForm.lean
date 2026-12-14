import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainStiffness

/-!
# spring_chain_stiffness_quadratic_form

Topic: classical_mechanics   Node: 2388d7f89021

Provenance: helper lemma. sanity lemma for the definition spring_chain_stiffness (OP-3551): its quadratic form is the elastic energy

For every k : Fin n → ℝ and u : Fin (n + 1) → ℝ, the quadratic form u ⬝ (L u) of L = spring_chain_stiffness k equals ∑ i : Fin n, k i * (u i.succ − u i.castSucc)^2.
-/

theorem spring_chain_stiffness_quadratic_form {n : ℕ} (k : Fin n → ℝ) (u : Fin (n + 1) → ℝ) :
    dotProduct u (Matrix.mulVec (spring_chain_stiffness k) u) = ∑ i : Fin n, k i * (u i.succ - u i.castSucc) ^ 2 := by
  have hu : ∀ i : Fin n, ∑ a : Fin (n + 1), u a * (((if a = i.succ then 1 else 0) : ℝ) - (if a = i.castSucc then 1 else 0)) = u i.succ - u i.castSucc := by
    intro i
    simp [mul_sub, Finset.sum_sub_distrib]
  simp only [dotProduct, Matrix.mulVec, spring_chain_stiffness, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun b _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_two, ← hu i, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring
