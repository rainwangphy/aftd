import AFTD.Prelude

/-!
# is_unique_on

Topic: combinatorics   Node: 0fdd6ebb6f54

Provenance: formalization of a published result. Source: arXiv:2611.30718 Section 1

An edge-coloring c has a unique color on a finite vertex subset s if there exists a color that appears on exactly one edge spanned by distinct vertices in s.
-/

open Finset in
/-- A coloring has a unique color on a vertex subset if some color appears on exactly one edge. -/
def is_unique_on {V α : Type*} [DecidableEq V] (c : Sym2 V → α) (s : Finset V) : Prop := ∃ k : α, ∃! e, e ∈ s.offDiag.image (fun p => s(p.1, p.2)) ∧ c e = k
