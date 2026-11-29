import AFTD.Prelude

/-!
# permutation_orders

Topic: information   Node: dbd0f1df4174

Provenance: formalization of a published result. Source: arXiv:2605.15063

For any natural number n, permutation_orders n is the finite set of distinct orders of permutations in the symmetric group S_n.
-/

/-- The set of distinct orders of all permutations in the symmetric group S_n. -/
noncomputable def permutation_orders (n : ℕ) : Finset ℕ := Finset.image orderOf (Finset.univ : Finset (Equiv.Perm (Fin n)))
