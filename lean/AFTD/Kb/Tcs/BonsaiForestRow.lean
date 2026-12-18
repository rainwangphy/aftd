import AFTD.Prelude

/-!
# bonsai_forest_row

Topic: combinatorics   Node: 960d082f6627

Provenance: helper lemma. OP-3598. The unweighted part of bonsai_hook_row, restricted to a forest. Used in bonsai_local_hook_recovery and bonsai_forest_rows_injective.

For the restriction of the relation A to the vertex set U, sum X raised to the number of vertices in U with no descendant in the sample, over all m-element samples in U. Common ancestors carry no extra weight.
-/

noncomputable def bonsai_forest_row {n : ℕ} (A : Fin n → Fin n → Prop) (U : Finset (Fin n))
    (m : ℕ) : Polynomial ℤ := by
  classical
  exact ∑ S ∈ U.powersetCard m,
    Polynomial.X ^ (U.filter (fun x => ∀ y ∈ S, ¬ A x y)).card
