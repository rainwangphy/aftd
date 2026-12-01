import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# even_linked_double_star_connected

Topic: combinatorics   Node: 4c279673317a

Provenance: helper lemma. arXiv:2611.19632, Section 2

For any p ≥ 1 and natural numbers n and m, the even-linked double star S_{2p}(n, m) is connected.
-/

open SimpleGraph Classical

/-- The even-linked double star S_{2p}(n, m) is connected for all p ≥ 1. -/
theorem even_linked_double_star_connected (p n m : ℕ) (hp : 1 ≤ p) :
    (even_linked_double_star p n m).Connected := by
  let G := even_linked_double_star p n m
  let u : Fin (2*p) := ⟨0,by omega⟩
  let z : Fin (2*p) := ⟨2*p-1,by omega⟩
  let f : pathGraph (2*p) →g G := ⟨Sum.inl,fun {i j} h => ⟨fun eq => h.ne (Sum.inl.inj eq),
    Or.inl (Or.inl ⟨i,j,rfl,rfl,pathGraph_adj.mp h⟩)⟩⟩
  have path (i : Fin (2*p)) : G.Reachable (.inl u) (.inl i) :=
    ((pathGraph_preconnected (2*p)) u i).map f
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨Sum.inl u,?_⟩
  rintro (i|l|r)
  · exact path i
  · exact (show G.Adj (.inl u) (.inr (.inl l)) from
      ⟨by simp,Or.inl (Or.inr (.inl ⟨u,l,rfl,.inl ⟨rfl,rfl⟩⟩))⟩).reachable
  · exact (path z).trans (show G.Adj (.inl z) (.inr (.inr r)) from
      ⟨by simp,Or.inl (Or.inr (.inr ⟨z,r,by dsimp [z]; omega,.inl ⟨rfl,rfl⟩⟩))⟩).reachable
