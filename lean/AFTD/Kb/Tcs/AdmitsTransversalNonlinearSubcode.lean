import AFTD.Prelude
import AFTD.Kb.Tcs.IsTransversalSubcode

/-!
# admits_transversal_nonlinear_subcode

Topic: information   Node: c9e1e76c75f3

Provenance: formalization of a published result. Source: arXiv:2612.27234 Section 6

For fields F and K with an algebra structure making K an F-algebra, a natural number β, and a K-subspace M of (Fin n → K), admits_transversal_nonlinear_subcode F K β M asserts that there exists an F-subspace C of (Fin n → K) such that C is a transversal subcode in M of F-dimension (finrank_F K) * β and C is not K-linear.
-/

/-- Predicate asserting that M admits a transversal F-subcode of dimension [K:F]*β that is not K-linear. -/
def admits_transversal_nonlinear_subcode (F K : Type*) [Field F] [Field K] [Algebra F K] {n : ℕ}
    (β : ℕ) (M : Subspace K (Fin n → K)) : Prop := ∃ C : Subspace F (Fin n → K), is_transversal_subcode F K β M C ∧
    ¬ ∀ (c : K) (v : Fin n → K), v ∈ C → c • v ∈ C
