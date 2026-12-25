import AFTD.Prelude

/-!
# delta_plus

Topic: approximation   Node: 12cf2e998979

Provenance: formalization of a published result. Source: arXiv:2311.09941

Given a natural number n (implicit), a finite set of directed arcs `arcs : Finset (Fin n × Fin n)` and a finite set of vertices `S : Finset (Fin n)`, `delta_plus arcs S` is the sub-finset of `arcs` consisting of pairs `a ∈ arcs` such that `a.1 ∈ S` and `a.2 ∉ S`.
-/

/-- The sub-finset of directed arcs leaving a vertex subset S. -/
def delta_plus {n : ℕ} (arcs : Finset (Fin n × Fin n)) (S : Finset (Fin n)) : Finset (Fin n × Fin n) := arcs.filter (fun a ↦ a.1 ∈ S ∧ a.2 ∉ S)
