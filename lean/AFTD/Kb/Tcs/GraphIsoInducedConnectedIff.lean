import AFTD.Prelude

/-!
# graph_iso_induced_connected_iff

Topic: graphs   Node: 2f4df79502cc

Provenance: helper lemma. Five-block path count toward arXiv:2612.00029, Conjecture 1.

Connectedness of a finite induced vertex set is preserved by a graph isomorphism.
-/

theorem graph_iso_induced_connected_iff {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H) (S : Finset V) :
    (G.induce (S : Set V)).Connected ↔
      (H.induce ((S.map e.toEquiv.toEmbedding : Finset W) : Set W)).Connected := by
  classical
  let T : Set W := ((S.map e.toEquiv.toEmbedding : Finset W) : Set W)
  have hT : e.toEquiv '' (S : Set V) = T := by
    ext w
    simp [T]
  let f : (G.induce (S : Set V)) ≃g (H.induce T) :=
    { toEquiv := (Equiv.image e.toEquiv (S : Set V)).trans (Equiv.setCongr hT)
      map_rel_iff' := by
        intro x y
        change H.Adj (e x.val) (e y.val) ↔ G.Adj x.val y.val
        exact e.map_rel_iff }
  exact f.connected_iff
