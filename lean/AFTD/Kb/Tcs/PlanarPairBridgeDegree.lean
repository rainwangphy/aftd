import AFTD.Prelude
import AFTD.Kb.Tcs.PlanarPairAttachmentBound
import AFTD.Kb.Tcs.SimpleGraphIsPlanar

/-!
# planar_pair_bridge_degree

Topic: graphs   Node: 2cfebadbd79a

Provenance: helper lemma. Submitted by @jowicoff, GH-8. Strong odd colorings of planar graphs with at most 192 colors, v1.0, 2026-12-29, https://joshuawicoff.com/strong-odd-planar/StrongOdd-Planar-192-v1.0.pdf, §3, auxiliary separation argument for the conflict graph on a parallel class.

In a planar graph let x,y,z be distinct, and T a finite set of common neighbors of y and z excluding x. For every t in T assume some connected induced vertex set avoiding y,z,T touches both x and t by edges. Then T has at most two members.
-/

theorem planar_pair_bridge_degree {V : Type*} (G : SimpleGraph V)
    (pl : simple_graph_is_planar G) {y z x : V} (ne : y ≠ z) (xy : x ≠ y) (xz : x ≠ z)
    (T : Finset V) (out : x ∉ T)
    (links : ∀ t ∈ T, G.Adj y t ∧ G.Adj z t ∧
      ∃ C : Set V, (G.induce C).Connected ∧ y ∉ C ∧ z ∉ C ∧ (∀ u ∈ T, u ∉ C) ∧
        (∃ v ∈ C, G.Adj x v) ∧ ∃ w ∈ C, G.Adj w t) :
    T.card ≤ 2 := by
  let good (C : Set V) := (G.induce C).Connected ∧ x ∈ C ∧ y ∉ C ∧ z ∉ C ∧ ∀ u ∈ T, u ∉ C
  let A := {v | ∃ C : Set V, good C ∧ v ∈ C}
  have start : good {x} :=
    ⟨SimpleGraph.Connected.of_subsingleton,Set.mem_singleton _,
     fun h => xy (Set.mem_singleton_iff.mp h).symm,
     fun h => xz (Set.mem_singleton_iff.mp h).symm,
     fun u hu h => out ((Set.mem_singleton_iff.mp h) ▸ hu)⟩
  have conn : (G.induce A).Connected := by
    apply SimpleGraph.induce_connected_of_patches x (show x ∈ A from ⟨{x},start,Set.mem_singleton _⟩)
    rintro v ⟨C,h,hv⟩
    exact ⟨C,fun u hu => ⟨C,h,hu⟩,h.2.1,hv,h.1.preconnected _ _⟩
  have ay : y ∉ A := by rintro ⟨C,h,hy⟩; exact h.2.2.1 hy
  have az : z ∉ A := by rintro ⟨C,h,hz⟩; exact h.2.2.2.1 hz
  apply planar_pair_attachment_bound G pl ne A conn ay az T
  intro t ht
  obtain ⟨a,b,C,hc,ny,nz,dis,⟨v,hv,hx⟩,w,hw,wt⟩ := links t ht
  have g : good ({x} ∪ C) := by
    refine ⟨SimpleGraph.connected_induce_union start.1.preconnected hc.preconnected
      (Set.mem_singleton x) hv hx,Set.mem_union_left _ (Set.mem_singleton x),?_,?_,?_⟩
    · exact fun h => h.elim start.2.2.1 ny
    · exact fun h => h.elim start.2.2.2.1 nz
    exact fun u hu h => h.elim (start.2.2.2.2 u hu) (dis u hu)
  refine ⟨?_,a,b,w,⟨_,g,Set.mem_union_right _ hw⟩,wt⟩
  rintro ⟨D,h,hd⟩
  exact h.2.2.2.2 t ht hd
