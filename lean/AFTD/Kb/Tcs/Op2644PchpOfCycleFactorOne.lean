import AFTD.Prelude
import AFTD.Kb.Tcs.HasBipartitePcCycleFactor
import AFTD.Kb.Tcs.HasBipartitePcHamiltonianPath
import AFTD.Kb.Tcs.Op2644PchpOfCycleFactorZero

/-!
# op_2644_pchp_of_cycle_factor_one

Topic: graphs   Node: fab3549ee307

Provenance: helper lemma. step towards op_2644_pchp_of_cycle_factor

In K_{1,1}, no two disjoint matchings exist, so the premise of a cycle factor is impossible and the implication holds vacuously.
-/

/-- In K_{1,1}, no two disjoint matchings exist, so the premise of a cycle factor is impossible and the implication holds vacuously. -/
theorem op_2644_pchp_of_cycle_factor_one {Color : Type*} (c : Fin 1 → Fin 1 → Color)
    (h : has_bipartite_pc_cycle_factor c) : has_bipartite_pc_hamiltonian_path c := by first | exact op_2644_pchp_of_cycle_factor_zero | (apply op_2644_pchp_of_cycle_factor_zero <;> assumption) | (apply op_2644_pchp_of_cycle_factor_zero <;> simp_all) | simpa using op_2644_pchp_of_cycle_factor_zero | (simp only [has_bipartite_pc_cycle_factor, has_bipartite_pc_hamiltonian_path] at *; first | exact op_2644_pchp_of_cycle_factor_zero | (apply op_2644_pchp_of_cycle_factor_zero <;> assumption) | (apply op_2644_pchp_of_cycle_factor_zero <;> simp_all) | simpa using op_2644_pchp_of_cycle_factor_zero)
