import AFTD.Prelude

/-!
# complete_bipartite_index

Topic: quantum_mechanics   Node: 80ffc14f3ad6

Provenance: helper lemma. step towards op_2906_randomized_complete_bipartite_negativity_rare_failure_sqrt_law

The index type of the density matrix / partial transpose of the randomized graph state of K_{m,m}: a pair of bit-strings of length m, one for each qubit half.
-/

/-- Index type for the two m-qubit halves of the K_{m,m} graph state. -/
abbrev complete_bipartite_index (m : ℕ) : Type := (Fin m → Fin 2) × (Fin m → Fin 2)
