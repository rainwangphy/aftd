import AFTD.Prelude
import AFTD.Kb.Tcs.DirDist

/-!
# digraph_dist

Topic: graphs   Node: 22d2c8b003ae

Provenance: formalization of a published result. Source: arXiv:2611.36548 Section 2

For a finite type V with adjacency relation adj : V → V → Prop and vertices s, v : V, the distance digraph_dist adj s v : ℤ is the directed shortest-path distance coerced to ℤ when dir_dist adj s v = some d, and is the vertex count (Fintype.card V : ℤ) when dir_dist adj s v = ⊤ (i.e. when v is unreachable from s).
-/

/-- Directed distance from s to v as an integer in ℤ, returning Fintype.card V if unreachable. -/
noncomputable def digraph_dist {V : Type*} [Fintype V]
    (adj : V → V → Prop) (s v : V) : ℤ := match dir_dist adj s v with
  | some d => (d : ℤ)
  | ⊤ => (Fintype.card V : ℤ)
