import AFTD.Prelude
import AFTD.Kb.Tcs.PhiFamily

/-!
# phi_max

Topic: combinatorics   Node: 5f6feac076a7

Provenance: formalization of a published result. Source: scout/2612-27071-maximum-number-of-minimal-covers-of-a-family.md:111

For natural numbers k, p, and i, phi_max k p i is defined as the supremum in the natural numbers ℕ (taking sSup in ℕ) of the set of all natural numbers n such that there exists a k-uniform hypergraph F on ℕ (meaning every edge e ∈ F has cardinality k) with phi_family F p i = n.
-/

/-- The maximum number of minimal (p, i)-covers over all k-uniform hypergraphs, defined as the supremum in ℕ. -/
noncomputable def phi_max (k p i : ℕ) : ℕ := open scoped Classical in sSup { n : ℕ | ∃ (F : Finset (Finset ℕ)), (∀ e ∈ F, e.card = k) ∧ phi_family F p i = n }
