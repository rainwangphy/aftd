import AFTD.Prelude

/-!
# k2m_half_reduced_matrix

Topic: quantum_mechanics   Node: 8227568f92e9

Provenance: helper lemma. step towards op_2960_randomized_two_by_m_graph_state_negativity_decay_rate

The 4x4 symmetric block N_m = [[1, s, t, st], [s, a, 0, 0], [t, 0, 3, 0], [st, 0, 0, 1]] with a = 2^m - 1, s = sqrt(a), t = sqrt 3, which carries the four non-trivial eigenvalues of the p = 1/2 partial transpose of the randomized K_{2,m} graph state.
-/

/-- The 4x4 symmetric reduced block carrying the non-trivial eigenvalues of the p = 1/2 partial transpose. -/
noncomputable def k2m_half_reduced_matrix (m : ℕ) : Matrix (Fin 4) (Fin 4) ℝ := !![1, Real.sqrt ((2 : ℝ) ^ m - 1), Real.sqrt 3,
      Real.sqrt ((2 : ℝ) ^ m - 1) * Real.sqrt 3;
    Real.sqrt ((2 : ℝ) ^ m - 1), (2 : ℝ) ^ m - 1, 0, 0;
    Real.sqrt 3, 0, 3, 0;
    Real.sqrt ((2 : ℝ) ^ m - 1) * Real.sqrt 3, 0, 0, 1]
