import AFTD.Prelude
import AFTD.Kb.Tcs.IsUniqueOn

/-!
# is_clique_unique

Topic: combinatorics   Node: b934e6298788

Provenance: formalization of a published result. Source: arXiv:2611.30718 Section 1

An edge-coloring c is K_p-unique if every p-element subset of vertices contains a uniquely occurring edge color.
-/

/-- A coloring is K_p-unique if every p-clique has a uniquely occurring edge color. -/
def is_clique_unique {V α : Type*} [DecidableEq V] (c : Sym2 V → α) (p : ℕ) : Prop := ∀ s : Finset V, s.card = p → is_unique_on c s
