import AFTD.Prelude

/-!
# formula_is_nice

Topic: combinatorics   Node: e90e3f8b345d

Provenance: formalization of a published result. Source: arXiv:2612.26006, Section 7

A formula $F : Finset (List V)$ over a variable alphabet $V$ is nice if for every variable $v : V$, there is a fragment $P \in F$ such that the number of occurrences of $v$ in $P$, namely $(P.filter (· = v)).length$, is at least two.
-/

/-- A formula is nice if for every variable there is a fragment in which it occurs at least twice. -/
def formula_is_nice {V : Type*} [DecidableEq V] (F : Finset (List V)) : Prop := ∀ v : V, ∃ P ∈ F, 2 ≤ (P.filter (· = v)).length
