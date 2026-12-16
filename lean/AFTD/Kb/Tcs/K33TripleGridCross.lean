import AFTD.Prelude

/-!
# k33_triple_grid_cross

Topic: graphs   Node: 0c22bc141bc3

Provenance: helper lemma. step towards op_3631_triple_transversal_weight_upper_bound

The punctured row-and-column cross at (i0, j0) in the 3x3 grid: the two elements of row i0 other than (i0,j0) together with the two elements of column j0 other than (i0,j0).
-/

/-- The four-element punctured cross centred at (i0, j0) in Fin 3 × Fin 3. -/
def k33_triple_grid_cross (i0 j0 : Fin 3) : Finset (Fin 3 × Fin 3) := (Finset.univ.filter (fun x : Fin 3 × Fin 3 => x.1 = i0 ∧ x.2 ≠ j0)) ∪
    (Finset.univ.filter (fun x : Fin 3 × Fin 3 => x.2 = j0 ∧ x.1 ≠ i0))
