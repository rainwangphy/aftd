import AFTD.Prelude
import AFTD.Kb.Tcs.IsTriorthogonalMatrix
import AFTD.Kb.Tcs.TriorthogonalZDistance

/-!
# triorthogonal_code_min_length

Topic: information   Node: 8c7dc829be01

Provenance: formalization of a published result. Source: arXiv:2612.41005, Section I

The minimum block length n_2(k, d_Z) of a binary triorthogonal code with k logical qubits (odd-weight rows) and Z-distance at least d_Z, defined as the infimum of block lengths n for which there exist an h by n even-weight check matrix B and a k by n odd-weight logical matrix L forming a triorthogonal matrix with Z-distance at least d_Z.
-/

/-- Minimum block length n_2(k, d_Z) of a binary triorthogonal code with k logical qubits and Z-distance at least d_Z. -/
noncomputable def triorthogonal_code_min_length (k d_Z : ℕ) : ℕ := sInf { n : ℕ | ∃ (h : ℕ) (B : Matrix (Fin h) (Fin n) (ZMod 2)) (L : Matrix (Fin k) (Fin n) (ZMod 2)),
    is_triorthogonal_matrix (Matrix.fromRows B L) ∧
    (∀ i : Fin h, ∑ c : Fin n, B i c = 0) ∧
    (∀ j : Fin k, ∑ c : Fin n, L j c = 1) ∧
    d_Z ≤ triorthogonal_z_distance B L }
