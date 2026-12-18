import AFTD.Prelude

/-!
# bonsai_forest_omissions

Topic: combinatorics   Node: e13d323efdc2

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 and the hook formulation of Corollary 7.7. Used for the uniform high hook window when branch orders are bounded. Experiments 66613 and 66649.

For the induced relation on U, sum t to the number of omitted vertices in U times Y to the number of vertices in U with no sampled descendant in U, over all subsets of U. The outer polynomial variable is Y.
-/

noncomputable def bonsai_forest_omissions {n : ℕ} (A : Fin n → Fin n → Prop)
    (U : Finset (Fin n)) : Polynomial (Polynomial ℚ) := by
  classical
  exact ∑ S ∈ U.powerset, Polynomial.C (Polynomial.X^(U.card-S.card)) *
    Polynomial.X^(U.card-(U.filter (fun x => ∃ y ∈ S, A x y)).card)
