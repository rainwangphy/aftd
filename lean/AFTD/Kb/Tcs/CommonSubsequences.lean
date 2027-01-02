import AFTD.Prelude

/-!
# common_subsequences

Topic: information   Node: 7270810236f6

Provenance: formalization of a published result. Source: arXiv:2612.50645, Section II-A

For an alphabet α with decidable equality, a target length L, and lists u and v over α, common_subsequences L u v is the finite set (Finset) of sublists of length L common to both u and v, defined as the intersection of (u.sublistsLen L).toFinset and (v.sublistsLen L).toFinset.
-/

/-- The finite set of common sublists of length L between two lists u and v. -/
def common_subsequences {α : Type*} [DecidableEq α] (L : ℕ) (u v : List α) : Finset (List α) := (u.sublistsLen L).toFinset ∩ (v.sublistsLen L).toFinset
