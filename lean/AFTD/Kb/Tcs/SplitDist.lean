import AFTD.Prelude

/-!
# split_dist

Topic: combinatorics   Node: 69db00159229

Provenance: formalization of a published result. Source: arXiv:2612.01710 Sec. 2

The split distance between two splits of a finite set represented by subsets A and B is the minimum of the cardinality of their symmetric difference and the cardinality of the symmetric difference of A with the complement of B.
-/

/-- Split distance between two splits on a finite ground set represented by subsets A and B. -/
def split_dist {α : Type*} [Fintype α] [DecidableEq α] (A B : Finset α) : ℕ := min (symmDiff A B).card (symmDiff A Bᶜ).card
