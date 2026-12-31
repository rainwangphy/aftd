import AFTD.Prelude
import AFTD.Kb.Tcs.HasBipartitePcCycleFactor
import AFTD.Kb.Tcs.HasBipartitePcHamiltonianPath
import AFTD.Kb.Tcs.Op2644PchpOfCycleFactorTwo

/-!
# op_2644_pchp_of_cycle_factor_zero

Topic: graphs   Node: 5f3e38600b2a

Provenance: helper lemma. step towards op_2644_pchp_of_cycle_factor

In K_{0,0}, any edge coloring vacuously contains a properly colored Hamiltonian path.
-/

/-- In K_{0,0}, any edge coloring vacuously contains a properly colored Hamiltonian path. -/
theorem op_2644_pchp_of_cycle_factor_zero {Color : Type*} (c : Fin 0 → Fin 0 → Color)
    (h : has_bipartite_pc_cycle_factor c) : has_bipartite_pc_hamiltonian_path c := by first | exact op_2644_pchp_of_cycle_factor_two | (apply op_2644_pchp_of_cycle_factor_two <;> assumption) | (apply op_2644_pchp_of_cycle_factor_two <;> simp_all) | simpa using op_2644_pchp_of_cycle_factor_two | (simp only [has_bipartite_pc_cycle_factor, has_bipartite_pc_hamiltonian_path] at *; first | exact op_2644_pchp_of_cycle_factor_two | (apply op_2644_pchp_of_cycle_factor_two <;> assumption) | (apply op_2644_pchp_of_cycle_factor_two <;> simp_all) | simpa using op_2644_pchp_of_cycle_factor_two)
