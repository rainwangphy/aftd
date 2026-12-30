import AFTD.Prelude

/-!
# unit_interval_graph

Topic: online_algorithms   Node: e8422f7a1888

Provenance: formalization of a published result. Source: arXiv:2612.41520 Section 2

The unit interval graph associated to a list of real centers L is the simple graph with vertices Fin L.length where two distinct indices i and j are adjacent if and only if |L.get i - L.get j| ≤ 1.
-/

/-- The unit interval intersection graph with vertex set Fin L.length for a list of centers in ℝ. -/
def unit_interval_graph (L : List ℝ) : SimpleGraph (Fin L.length) := {
  Adj := fun i j => i ≠ j ∧ |L.get i - L.get j| ≤ 1
  symm := ⟨fun a b ⟨hne, hdist⟩ => ⟨hne.symm, by rw [abs_sub_comm]; exact hdist⟩⟩
  loopless := ⟨fun a ⟨hne, _⟩ => hne rfl⟩
}
