import AFTD.Prelude
import AFTD.Kb.Tcs.CutEndGadget
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CycleGraphConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CycleGraphRootedConnectedVertexSubsetCount
import AFTD.Kb.Tcs.GraphIsoInducedConnectedIff
import AFTD.Kb.Tcs.PathGraphEndpointConnectedVertexSubsetCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.G

/-!
# cut_end_gadget_connected_count

Topic: graphs   Node: a157ca15d85a

Provenance: helper lemma. Endpoint gadget counts for the one-bead decomposition toward arXiv:2612.00029, Conjecture 1.

The endpoint gadget of order n≥2 has n(n−1)+1 connected induced sets, reduced by one in the three-vertex fork.
-/

section
namespace CycleCut1491

theorem star_iff {V : Type*} [Fintype V] [DecidableEq V] (r : V) (S : Finset V) :
    ((SimpleGraph.starGraph r).induce (S : Set V)).Connected ↔ r∈S ∨ S.card=1 := by
  classical
  constructor
  · intro h
    by_cases hr : r∈S
    · exact Or.inl hr
    right
    obtain ⟨x⟩ := h.nonempty
    apply Finset.card_eq_one.mpr
    refine ⟨x.val,?_⟩
    ext t
    rw [Finset.mem_singleton]
    constructor
    · intro ht
      obtain ⟨w⟩ := h (⟨t,ht⟩ : (S : Set V)) x
      have no_edge (u v : (S : Set V)) :
          ¬ ((SimpleGraph.starGraph r).induce (S : Set V)).Adj u v := by
        intro h
        rcases (SimpleGraph.starGraph_adj.mp h).2 with h | h
        · exact hr (h ▸ u.property)
        · exact hr (h ▸ v.property)
      have same {u v : (S : Set V)}
          (p : ((SimpleGraph.starGraph r).induce (S : Set V)).Walk u v) : u=v := by
        cases p with
        | nil => rfl
        | cons e _ => exact (no_edge _ _ e).elim
      exact congrArg Subtype.val (same w)
    · rintro rfl; exact x.property
  · rintro (hr | hcard)
    · apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
      refine ⟨⟨r,hr⟩,fun x => ?_⟩
      by_cases he : x.val=r
      · have hx : x = ⟨r,hr⟩ := Subtype.ext he
        rw [hx]
      · apply SimpleGraph.Adj.reachable
        exact SimpleGraph.starGraph_adj_center_iff.mpr (Ne.symm he)
    · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp hcard
      apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
      refine ⟨⟨v,Finset.mem_singleton_self _⟩,fun x => ?_⟩
      have he : x = ⟨v,Finset.mem_singleton_self _⟩ := Subtype.ext (Finset.mem_singleton.mp x.property)
      rw [he]

def forkSets : Finset (Finset (Fin 3)) :=
  Finset.univ.filter (fun S => (0 : Fin 3)∈S ∨ S.card=1)
def rootedForkSets : Finset (Finset (Fin 3)) :=
  Finset.univ.filter (fun S => (0 : Fin 3)∈S)

theorem fork_total : connected_vertex_subset_count (SimpleGraph.starGraph (0 : Fin 3)) = 6 := by
  classical
  have hc : forkSets.card=6 := by decide +kernel
  rw [←hc]
  unfold connected_vertex_subset_count forkSets
  apply congrArg Finset.card
  ext S
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,star_iff]

theorem fork_root : connected_vertex_subset_count_through (SimpleGraph.starGraph (0 : Fin 3)) 0 = 4 := by
  classical
  have hc : rootedForkSets.card=4 := by decide +kernel
  rw [←hc]
  unfold connected_vertex_subset_count_through rootedForkSets
  apply congrArg Finset.card
  ext S
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,star_iff]
  tauto

theorem gadget_total (n : ℕ) (hn : 2 ≤ n) :
  connected_vertex_subset_count (cut_end_gadget n hn) = n*(n-1)+1-(if n=3 then 1 else 0) := by
  by_cases h : n=3
  · subst n; simpa [cut_end_gadget] using fork_total
  · simpa [cut_end_gadget,h] using total n hn

theorem gadget_root (n : ℕ) (hn : 2 ≤ n) :
  connected_vertex_subset_count_through (cut_end_gadget n hn) ⟨0,by omega⟩ = 1+n*(n-1)/2 := by
  by_cases h : n=3
  · subst n; simpa [cut_end_gadget] using fork_root
  · simpa [cut_end_gadget,h] using rooted n hn ⟨0,by omega⟩

theorem rooted_iso {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H) (v : V) :
    connected_vertex_subset_count_through G v = connected_vertex_subset_count_through H (e v) := by
  classical
  unfold connected_vertex_subset_count_through
  apply Finset.card_bijective e.toEquiv.finsetCongr e.toEquiv.finsetCongr.bijective
  intro S
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Equiv.finsetCongr_apply]
  apply and_congr _ (graph_iso_induced_connected_iff G H e S)
  constructor
  · intro hv
    exact Finset.mem_map.mpr ⟨v,hv,rfl⟩
  · intro h
    obtain ⟨u,hu,he⟩ := Finset.mem_map.mp h
    exact e.injective he ▸ hu

theorem path_last (m : ℕ) :
    connected_vertex_subset_count_through (SimpleGraph.pathGraph (m+1)) ⟨m,by omega⟩ = m+1 := by
  let e : SimpleGraph.pathGraph (m+1) ≃g SimpleGraph.pathGraph (m+1) :=
    { toEquiv := Fin.revPerm
      map_rel_iff' := by
        intro u v
        simp only [SimpleGraph.pathGraph_adj,Fin.revPerm_apply,Fin.val_rev]
        have := u.isLt
        have := v.isLt
        omega }
  let z : Fin (m+1) := ⟨0,by omega⟩
  have ez : e z = ⟨m,by omega⟩ := by apply Fin.ext; simp [e,z,Fin.rev]
  rw [←ez,←rooted_iso _ _ e z]
  exact path_graph_endpoint_connected_vertex_subset_count (m+1) (by omega)

end CycleCut1491
end

theorem cut_end_gadget_connected_count (n : ℕ) (hn : 2 ≤ n) :
  connected_vertex_subset_count (cut_end_gadget n hn) = n*(n-1)+1-(if n=3 then 1 else 0) := by exact CycleCut1491.gadget_total n hn
