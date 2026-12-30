import AFTD.Prelude
import AFTD.Kb.Optimization.SubmodularWitness23

/-!
# submodular_witness23_selected_B_count

Topic: submodular   Node: 4435024a09b0

Provenance: helper lemma. step towards submodular_sign_sweep_approximation_ratio_upper_bound

Number of B-items (elements 3,…,22 of Fin 23) that precede at most 1 A-item in the order induced by π.
-/

/-- Count of selected B-items for the 23-element witness, expressed purely in terms of the order of π. -/
noncomputable def submodular_witness23_selected_B_count (π : Equiv.Perm (Fin 23)) : ℕ := (Finset.univ.filter (fun i : Fin 23 => 3 ≤ (i : ℕ) ∧
    (Finset.univ.filter (fun j : Fin 23 => (j : ℕ) < 3 ∧ π.symm j < π.symm i)).card < 2)).card
