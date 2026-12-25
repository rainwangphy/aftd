import AFTD.Prelude

/-!
# mr_grid_cycle_edges

Topic: information   Node: 4169fdf0edc1

Provenance: helper lemma. step towards op_4443_five_row_mr_grid_char2_baseline_bound

The set of $k$ directed row-pair edges of a directed row cycle $(a_0 \to a_1 \to \dots \to a_{k-1} \to a_0)$.
-/

/-- Directed edge set of a row cycle. -/
noncomputable def mr_grid_cycle_edges {k : ℕ} [NeZero k] (a : Fin k → Fin 5) : Finset (Fin 5 × Fin 5) := Finset.univ.image (fun t : Fin k => (a t, a (t + 1)))
