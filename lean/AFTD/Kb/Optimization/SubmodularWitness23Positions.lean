import AFTD.Prelude
import AFTD.Kb.Optimization.SubmodularWitness23

/-!
# submodular_witness23_positions

Topic: submodular   Node: c6670dbe087d

Provenance: helper lemma. step towards submodular_sign_sweep_approximation_ratio_upper_bound

The set of positions in the ordering π 0, π 1, …, π 22 that are occupied by the three A-items 0, 1, 2.
-/

/-- The 3-subset of positions of the A-items in the ordering induced by π. -/
noncomputable def submodular_witness23_positions (π : Equiv.Perm (Fin 23)) : Finset (Fin 23) := Finset.univ.filter (fun i : Fin 23 => (π i : ℕ) < 3)
