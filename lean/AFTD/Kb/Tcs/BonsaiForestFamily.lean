import AFTD.Prelude

/-!
# bonsai_forest_family

Topic: combinatorics   Node: 7e12df63f2cb

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 and the hook formulation of Corollary 7.7. Used for reconstruction under repeated forest grafting with a fixed background.

The polynomial in x with coefficients in the real polynomial ring in z formed by adding z to the sample size times x to the ancestor union size over all samples inside the specified set U. Ancestry is restricted to U.
-/

noncomputable def bonsai_forest_family {n : ℕ} (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :
    Polynomial (Polynomial ℝ) := by
  classical
  exact ∑ S ∈ U.powerset, Polynomial.C (Polynomial.X^S.card) *
    Polynomial.X ^ (U.filter (fun x => ∃ y ∈ S, A x y)).card
