import AFTD.Prelude

/-!
# split_side_singleton_cells

Topic: combinatorics   Node: cc76cc2ac51a

Provenance: helper lemma. step towards near_quadratic_packing_two_weakly_compatible_splits

For a family P of split sides on Fin n, the set of "singleton-cell points" is the union, over all four-element subfamilies T ⊆ P, of the points x whose cell with respect to T — the set of points y having, for every side B in T, the same membership in B as x — is a singleton.
-/

/-- The set of points that form a singleton cell for some four sides of P. -/
noncomputable def split_side_singleton_cells {n : ℕ} (P : Finset (Finset (Fin n))) : Finset (Fin n) := (P.powerset.filter (fun T => T.card = 4)).biUnion fun T =>
    Finset.univ.filter fun x : Fin n =>
      (Finset.univ.filter fun y : Fin n => ∀ B ∈ T, (y ∈ B ↔ x ∈ B)).card = 1
