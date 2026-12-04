import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo

/-!
# path_graph_endpoint_pair_connected_count

Topic: graphs   Node: fef9b9cc5ad5

Provenance: helper lemma. Path block signature toward arXiv:2612.00029, Conjecture 1.

Exactly one connected induced vertex set of a nonempty path contains both its endpoints, including a one-vertex path.
-/

private theorem path_walk_crossing {m : ℕ} {S : Set (Fin (m+1))}
    {u v : S} (w : ((SimpleGraph.pathGraph (m+1)).induce S).Walk u v) :
    ∀ t : Fin (m+1), u.val.val ≤ t.val → t.val ≤ v.val → t ∈ S := by
  induction w with
  | @nil v =>
    intro t hlo hhi
    have heq : t = v.val := Fin.ext (by omega)
    rw [heq]
    exact v.property
  | @cons u v w huv p ih =>
    intro t hlo hhi
    by_cases heq : u.val = t
    · rw [←heq]
      exact u.property
    · have hne : u.val.val ≠ t.val := by
        intro hh
        exact heq (Fin.ext hh)
      have huv' : u.val.val+1=v.val.val ∨ v.val.val+1=u.val.val := by
        exact SimpleGraph.pathGraph_adj.mp huv
      apply ih t ?_ hhi
      omega

theorem path_graph_endpoint_pair_connected_count (m : ℕ) :
    connected_vertex_subset_count_through_two (SimpleGraph.pathGraph (m+1))
      (⟨0,by omega⟩ : Fin (m+1)) ⟨m,by omega⟩ = 1 := by
  classical
  unfold connected_vertex_subset_count_through_two
  apply Finset.card_eq_one.mpr
  refine ⟨Finset.univ,?_⟩
  ext S
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · rintro ⟨h0,hm,hconn⟩
    apply Finset.eq_univ_iff_forall.mpr
    intro t
    have hw : ((SimpleGraph.pathGraph (m+1)).induce (S : Set (Fin (m+1)))).Reachable
        ⟨⟨0,by omega⟩,h0⟩ ⟨⟨m,by omega⟩,hm⟩ := hconn _ _
    obtain ⟨walk⟩ := hw
    apply path_walk_crossing walk t
    · change 0 ≤ t.val
      omega
    · change t.val ≤ m
      have := t.isLt
      omega
  · intro h
    subst S
    refine ⟨by simp,by simp,?_⟩
    have hh := (SimpleGraph.induceUnivIso (SimpleGraph.pathGraph (m+1))).connected_iff.mpr
      (SimpleGraph.pathGraph_connected m)
    have hU : (((Finset.univ : Finset (Fin (m+1))) : Set (Fin (m+1)))) = Set.univ := by
      ext v
      simp
    rw [hU]
    exact hh
