import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# joined_graph_connected

Topic: algorithms   Node: 9c34d89849d7

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; formalization of the one-point-sum comparison adversary.

The union of two connected graphs embedded into a common vertex type is connected when their images cover the type and their specified roots coincide.
-/

open scoped Classical

theorem joined_graph_connected {X Y Z : Type*}
    (G1 : SimpleGraph X) (G2 : SimpleGraph Y) (f : X ↪ Z) (g : Y ↪ Z)
    (root1 : X) (root2 : Y) (root : f root1 = g root2)
    (cover : ∀ z, (∃ x, f x = z) ∨ (∃ y, g y = z))
    (hc1 : G1.Connected) (hc2 : G2.Connected) : (G1.map f ⊔ G2.map g).Connected := by
  let H := G1.map f ⊔ G2.map g
  let h1 : G1 →g H := ⟨f, by
    intro u v e
    exact (show G1.map f ≤ H from le_sup_left) ((SimpleGraph.map_adj f G1 (f u) (f v)).mpr ⟨u,v,e,rfl,rfl⟩)⟩
  let h2 : G2 →g H := ⟨g, by
    intro u v e
    exact (show G2.map g ≤ H from le_sup_right) ((SimpleGraph.map_adj g G2 (g u) (g v)).mpr ⟨u,v,e,rfl,rfl⟩)⟩
  letI : Nonempty Z := ⟨f root1⟩
  refine ⟨?_⟩
  have paths : ∀ z, H.Reachable (f root1) z := by
    intro z
    rcases cover z with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact (hc1 root1 x).map h1
    · rw [root]
      exact (hc2 root2 y).map h2
  exact fun x y => (paths x).symm.trans (paths y)
