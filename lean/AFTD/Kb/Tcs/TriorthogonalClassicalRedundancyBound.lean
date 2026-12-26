import AFTD.Prelude
import AFTD.Kb.Tcs.BinaryCodeMinRedundancy

/-!
# triorthogonal_classical_redundancy_bound

Topic: information   Node: 0201e3d7f2b5

Provenance: formalization of a published result. Source: arXiv:2612.41005, Theorem 1

The classical redundancy lower bound for a binary triorthogonal code with k logical qubits and Z-distance d_Z, defined as 3 * k + 3 * r_2(k, d_Z) + d_Z + ((r_2(k, d_Z) + d_Z) % 2), where r_2(k, d_Z) is the minimum redundancy of a binary linear code of dimension k and minimum distance at least d_Z.
-/

/-- Classical redundancy length lower bound 3k + 3r + d_Z + ((r + d_Z) mod 2) from arXiv:2612.41005. -/
noncomputable def triorthogonal_classical_redundancy_bound (k d_Z : ℕ) : ℕ := 3 * k + 3 * binary_code_min_redundancy k d_Z + d_Z + (binary_code_min_redundancy k d_Z + d_Z) % 2
