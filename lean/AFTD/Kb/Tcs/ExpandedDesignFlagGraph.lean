import AFTD.Prelude
import AFTD.Kb.Tcs.SymmetricDesign

/-!
# expanded_design_flag_graph

Topic: graphs   Node: b42ebc94e9a9

Provenance: formalization of a published result. Source: arXiv:2612.17499, Definition 3.1. The same edge rules define a graph also for K = 0, with the results below restricted to K ≥ 1.

For a finite symmetric design D and a natural number K, the simple graph on the disjoint union of point copies (p,i) for i in Fin K and incident flags (p,b). Distinct copies of the same point form a clique. A copy is adjacent to a flag exactly when their points agree. Flags are adjacent exactly when their blocks agree and their points differ. These are all edges.
-/

def expanded_design_flag_graph {P B : Type*} [Fintype P] [Fintype B] {k : ℕ}
    (D : SymmetricDesign P B k) (K : ℕ) :
    SimpleGraph ((P × Fin K) ⊕ {z : P × B // D.inc z.1 z.2}) := {
  Adj := fun x y => match x, y with
    | .inl u, .inl v => u.1 = v.1 ∧ u.2 ≠ v.2
    | .inl u, .inr f => u.1 = f.val.1
    | .inr f, .inl u => u.1 = f.val.1
    | .inr f, .inr g => f.val.2 = g.val.2 ∧ f.val.1 ≠ g.val.1
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact ⟨h.1.symm, Ne.symm h.2⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, Ne.symm h.2⟩
  loopless := by
    constructor
    intro x
    cases x <;> exact fun h => h.2 rfl
}
