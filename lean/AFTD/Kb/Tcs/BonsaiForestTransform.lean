import AFTD.Prelude

/-!
# bonsai_forest_transform

Topic: combinatorics   Node: 9f98da85c2ba

Provenance: helper lemma. OP-3598. Ancestor-union form of bonsai_forest_row used for repeated forest substitution. Experiment 66167.

For a vertex set U, sum z to the sample size times X to the number of vertices of U ancestral to at least one sampled vertex. Include every subset of U, including the empty set.
-/

noncomputable def bonsai_forest_transform {n : ℕ} (A : Fin n → Fin n → Prop) (U : Finset (Fin n))
    (z : ℝ) : Polynomial ℝ := by
  classical
  exact ∑ S ∈ U.powerset, Polynomial.C (z^S.card) *
    Polynomial.X ^ (U.filter (fun x => ∃ y ∈ S, A x y)).card
