import AFTD.Prelude

/-!
# path_adj_matrix

Topic: combinatorics   Node: 91be8f0f3e41

Provenance: formalization of a published result. Source: arXiv:2611.40762 Section 2.1

For a natural number n and a permutation π of Fin n, path_adj_matrix π is the matrix in Matrix (Fin n) (Fin n) (ZMod 2) whose (u, v) entry is 1 if (π.symm u).val + 1 = (π.symm v).val or (π.symm v).val + 1 = (π.symm u).val, and 0 otherwise.
-/

/-- Adjacency matrix of the Hamiltonian path associated with a permutation over ZMod 2. -/
def path_adj_matrix {n : ℕ} (π : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun u v =>
  if (π.symm u).val + 1 = (π.symm v).val ∨ (π.symm v).val + 1 = (π.symm u).val then 1 else 0
