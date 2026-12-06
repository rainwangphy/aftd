import AFTD.Prelude

/-!
# path_neighbors

Topic: combinatorics   Node: c8b2329f40ae

Provenance: formalization of a published result. Source: arXiv:2611.40762 Lemma 5.4

For a natural number n, a permutation π of Fin n, and a vertex v in Fin n, path_neighbors π v is the Finset (Fin n) of all vertices u in Fin n such that (π.symm u).val + 1 = (π.symm v).val or (π.symm v).val + 1 = (π.symm u).val.
-/

/-- The set of neighbors of a vertex in the Hamiltonian path associated with a permutation. -/
def path_neighbors {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) : Finset (Fin n) := Finset.filter (fun u => (π.symm u).val + 1 = (π.symm v).val ∨ (π.symm v).val + 1 = (π.symm u).val) Finset.univ
