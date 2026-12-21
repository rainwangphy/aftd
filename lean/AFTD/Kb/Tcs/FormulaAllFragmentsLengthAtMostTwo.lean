import AFTD.Prelude

/-!
# formula_all_fragments_length_at_most_two

Topic: combinatorics   Node: f87a8252a933

Provenance: formalization of a published result. Source: arXiv:2612.26006 Sec. 6

For any arbitrary type $V$, a formula $F : Finset (List V)$ has all fragments of length at most two if every fragment list $P \in F$ satisfies $P.length ≤ 2$.
-/

/-- For any type V, every fragment list in a formula F : Finset (List V) has length at most two. -/
def formula_all_fragments_length_at_most_two {V : Type*} (F : Finset (List V)) : Prop := ∀ P ∈ F, P.length ≤ 2
