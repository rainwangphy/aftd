import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphRotationFacePerm
import AFTD.Kb.Tcs.SimpleGraphIsRotationSystem

/-!
# simple_graph_is_polyhedral_rotation_system

Topic: graphs   Node: 38c1a0cd1008

Provenance: formalization of a published result. Source: arXiv:2612.12823 Sec. 1

A rotation system σ on a simple graph G is polyhedral if σ is a rotation system on G, every facial boundary is a cycle (for any darts d₁ and d₂ in the same cycle of the face permutation, if d₁.fst = d₂.fst then d₁ = d₂), and any two distinct face boundaries share at most one edge (for any darts d₁ and d₂, if d₁ and d₂ are in the same face cycle and d₁.symm and d₂.symm are in the same face cycle, then d₁ = d₂).
-/

/-- A rotation system σ on a simple graph G is polyhedral if every facial boundary is a cycle and distinct faces share at most one edge. -/
def simple_graph_is_polyhedral_rotation_system {V : Type*} (G : SimpleGraph V)
    (σ : Equiv.Perm G.Dart) : Prop :=
  simple_graph_is_rotation_system G σ ∧
  (∀ d₁ d₂ : G.Dart, (simple_graph_rotation_face_perm G σ).SameCycle d₁ d₂ → d₁.fst = d₂.fst → d₁ = d₂) ∧
  (∀ d₁ d₂ : G.Dart,
    (simple_graph_rotation_face_perm G σ).SameCycle d₁ d₂ →
    (simple_graph_rotation_face_perm G σ).SameCycle d₁.symm d₂.symm →
    d₁ = d₂)
