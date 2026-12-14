import AFTD.Prelude

/-!
# complete_bipartite_p1_parity_matrix

Topic: quantum_mechanics   Node: 958f445b9ca1

Provenance: helper lemma. step towards op_2910_perfect_graph_state_negativity_limit

For m : ℕ, the even-parity 0/1 matrix P on index set (Fin m → Fin 2) × (Fin m → Fin 2): its entry at (p, q) is 1 iff wt(p.1) + wt(q.1) and wt(p.2) + wt(q.2) are both even, where wt is the Hamming weight (the number of coordinates equal to 1).
-/

/-- The even-parity 0/1 matrix P = A ⊗ A whose entries record the parities of the Hamming weights of both halves of the index pair. -/
noncomputable def complete_bipartite_p1_parity_matrix (m : ℕ) :
    Matrix ((Fin m → Fin 2) × (Fin m → Fin 2)) ((Fin m → Fin 2) × (Fin m → Fin 2)) ℂ := Matrix.of fun p q =>
    if Even ((Finset.univ.filter (fun i => p.1 i = 1)).card + (Finset.univ.filter (fun i => q.1 i = 1)).card) ∧
       Even ((Finset.univ.filter (fun i => p.2 i = 1)).card + (Finset.univ.filter (fun i => q.2 i = 1)).card)
    then (1 : ℂ) else 0
