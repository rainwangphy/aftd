import AFTD.Prelude

/-!
# submodular_perm_prefix

Topic: submodular   Node: 958cd4b48b4e

Provenance: formalization of a published result. Source: arXiv:2612.43047 Section 3.1

For any natural number n, permutation π of Fin n, and natural number t, submodular_perm_prefix π t is the finset of elements π(i) for all i : Fin n such that (i : ℕ) < t, defined unconditionally for all t : ℕ by filtering Finset.univ by (· < t) and mapping via π.toEmbedding.
-/

/-- The prefix set of length t under a permutation of the ground set. -/
def submodular_perm_prefix {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin n) := (Finset.univ.filter (fun (i : Fin n) => (i : ℕ) < t)).map π.toEmbedding
