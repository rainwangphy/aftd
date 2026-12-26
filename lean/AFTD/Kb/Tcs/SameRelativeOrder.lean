import AFTD.Prelude

/-!
# same_relative_order

Topic: combinatorics   Node: f60829f62665

Provenance: formalization of a published result. Source: arXiv:2612.40442:77

Two lists of natural numbers u and v have the same relative order if their lengths are equal and for all indices i and j, u[i] < u[j] if and only if v[i] < v[j].
-/

/-- Decidable predicate checking whether two lists of natural numbers have the same relative order. -/
def same_relative_order (u v : List ℕ) : Bool :=
  if h : u.length = v.length then
    (List.finRange u.length).all fun i =>
      (List.finRange u.length).all fun j =>
        let i_v : Fin v.length := ⟨i.val, h ▸ i.isLt⟩
        let j_v : Fin v.length := ⟨j.val, h ▸ j.isLt⟩
        decide (u.get i < u.get j ↔ v.get i_v < v.get j_v)
  else
    false
