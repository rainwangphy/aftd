import AFTD.Prelude

/-!
# k2m_partial_transpose

Topic: quantum_mechanics   Node: 7e4a2b1f2ab5

Provenance: helper lemma. step towards op_2960_randomized_two_by_m_graph_state_negativity_decay_rate

The partial transpose (on the two centre qubits, side A) of the randomized graph state of K_{2,m} with gate success probability p: entry (a,b) is the (b.1,a.2),(a.1,b.2) entry of the randomized graph-state density matrix.
-/

/-- Partial transpose on the centre (A) side of the randomized K_{2,m} graph state at gate probability p. -/
noncomputable def k2m_partial_transpose (m : ℕ) (p : ℝ) : Matrix ((Fin 2 → Fin 2) × (Fin m → Fin 2)) ((Fin 2 → Fin 2) × (Fin m → Fin 2)) ℂ := Matrix.of fun a b =>
    (∑ F ∈ Finset.powerset (Finset.univ : Finset (Fin 2 × Fin m)),
      ((p ^ F.card * (1 - p) ^ (2 * m - F.card) : ℝ) : ℂ) •
        Matrix.of (fun (u v : (Fin 2 → Fin 2) × (Fin m → Fin 2)) =>
          ((1 : ℂ) / (2 : ℂ) ^ (m + 2)) *
          (∏ e ∈ F, if u.1 e.1 = 1 ∧ u.2 e.2 = 1 then (-1 : ℂ) else 1) *
          (∏ e ∈ F, if v.1 e.1 = 1 ∧ v.2 e.2 = 1 then (-1 : ℂ) else 1)))
      (b.1, a.2) (a.1, b.2)
