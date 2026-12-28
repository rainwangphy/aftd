import AFTD.Prelude
import AFTD.Kb.Tcs.CoordinateLine
import AFTD.Kb.Tcs.WengerGraph

/-!
# hammingIncidenceGraph

Topic: graphs   Node: b19477dd980f

Provenance: formalization of a published result. Source: arXiv:2612.38329 Section 1

Given a dimension d : ℕ and a type α, hammingIncidenceGraph d α is the SimpleGraph on vertices (Fin d → α) ⊕ CoordinateLine d α where a point x in the left component is adjacent to a coordinate line L in the right component if and only if x ∈ L.1.
-/

/-- The coordinate-line incidence graph I_d(α) of the Hamming graph. -/
def hammingIncidenceGraph (d : ℕ) (α : Type*) : SimpleGraph ((Fin d → α) ⊕ CoordinateLine d α) := {
  Adj := fun v w => match v, w with
    | Sum.inl x, Sum.inr L => x ∈ L.1
    | Sum.inr L, Sum.inl x => x ∈ L.1
    | _, _ => False
  symm := ⟨by
    rintro (x | L) (x' | L') h
    · contradiction
    · exact h
    · exact h
    · contradiction⟩
  loopless := ⟨by
    rintro (x | L) h <;> contradiction⟩
}
