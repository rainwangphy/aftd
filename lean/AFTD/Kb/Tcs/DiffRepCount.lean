import AFTD.Prelude

/-!
# diff_rep_count

Topic: combinatorics   Node: 4f26d63f6166

Provenance: formalization of a published result. Source: arXiv:2611.38615 "Exact Completion of Locally Few-Distance Sets in Odd Regular Polygons", Section 3

The difference representation count $r_A(h)$ of a shift $h$ is $|A \cap (A + h)|$.
-/

/-- Difference representation count: cardinality of A ∩ (A + h). -/
def diff_rep_count {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (h : G) : ℕ := open scoped Pointwise in (A ∩ (A + ({h} : Finset G))).card
