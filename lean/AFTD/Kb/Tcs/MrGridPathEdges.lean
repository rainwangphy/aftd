import AFTD.Prelude

/-!
# mr_grid_path_edges

Topic: information   Node: 149de78e6aee

Provenance: helper lemma. step towards op_4443_five_row_mr_grid_char2_baseline_bound

The set of $k$ directed row-pair edges of a directed row path $(a_0 \to a_1 \to \dots \to a_k)$.
-/

/-- Directed edge set of a row path. -/
noncomputable def mr_grid_path_edges {k : ℕ} (a : Fin (k + 1) → Fin 5) : Finset (Fin 5 × Fin 5) := Finset.univ.image (fun t : Fin k => (a t.castSucc, a t.succ))
