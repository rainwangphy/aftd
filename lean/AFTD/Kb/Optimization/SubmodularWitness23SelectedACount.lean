import AFTD.Prelude
import AFTD.Kb.Optimization.SubmodularWitness23

/-!
# submodular_witness23_selected_A_count

Topic: submodular   Node: e8f83c80a4ff

Provenance: helper lemma. step towards submodular_sign_sweep_approximation_ratio_upper_bound

Number of A-items (elements 0,1,2 of Fin 23) that precede at most 6 B-items in the order induced by π, i.e. the number of positions i with (π i) < 3 and fewer than 7 B-items strictly before position i.
-/

/-- Count of selected A-items for the 23-element witness, expressed purely in terms of the order of π. -/
noncomputable def submodular_witness23_selected_A_count (π : Equiv.Perm (Fin 23)) : ℕ := (Finset.univ.filter (fun i : Fin 23 => (i : ℕ) < 3 ∧
    (Finset.univ.filter (fun j : Fin 23 => 3 ≤ (j : ℕ) ∧ π.symm j < π.symm i)).card < 7)).card
