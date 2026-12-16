import AFTD.Prelude

/-!
# k33_triple_grid_family

Topic: graphs   Node: a0ab62d7f3c3

Provenance: helper lemma. step towards op_3631_triple_transversal_weight_upper_bound

The six triples of the K3,3 grid on Fin 3 × Fin 3: the three rows (fixed first coordinate) together with the three columns (fixed second coordinate).
-/

/-- The family of the three rows and three columns of the 3x3 grid Fin 3 × Fin 3. -/
def k33_triple_grid_family : Finset (Finset (Fin 3 × Fin 3)) := (Finset.univ.image (fun i : Fin 3 => Finset.univ.filter (fun x : Fin 3 × Fin 3 => x.1 = i))) ∪
    (Finset.univ.image (fun j : Fin 3 => Finset.univ.filter (fun x : Fin 3 × Fin 3 => x.2 = j)))
