import AFTD.Prelude
import AFTD.Kb.Tcs.IsGraphCut

/-!
# is_inclusion_maximal_cut

Topic: combinatorics   Node: e85d462b97e9

Provenance: formalization of a published result. Source: arXiv:2612.21463, Section 2

A cut C of a graph G is inclusion-maximal if it is not properly contained in any other cut of G.
-/

/-- A cut is inclusion-maximal if no cut of G properly contains it. -/
def is_inclusion_maximal_cut {V : Type*} (G : SimpleGraph V) (C : Set (Sym2 V)) : Prop :=
  is_graph_cut G C ∧ ∀ C', is_graph_cut G C' → C ⊆ C' → C' = C
