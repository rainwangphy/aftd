import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGeodesicCommonNeighborAtMostThree

/-!
# graph_geodesic_bridges_of_concentrated_complement

Topic: graphs   Node: 2340a08d4400

Provenance: helper lemma. Near-extremal graph structure for OP-2435, arXiv:2611.34295, section 3, and the fixed-size distance comparison in https://arxiv.org/html/2411.13439v1, section 4.

Suppose all vertices outside an isometric path lie in a set with pairwise graph distance at most two or in a set of b exceptional vertices. All but at most 2b+6 of the consecutive edges of the path are bridges. Two consecutive singleton distance layers have exactly one crossing edge.
-/

open Finset

private theorem graph_singleton_distance_layers_bridge {V : Type*} (G : SimpleGraph V) (r x y : V)
    (i : ℕ) (hx : G.dist r x=i) (hy : G.dist r y=i+1)
    (hxl : ∀ z, G.dist r z=i → z=x) (hyl : ∀ z, G.dist r z=i+1 → z=y) :
    G.IsBridge s(x,y) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨w⟩
  let S : Set V := {z | G.dist r z ≤ i}
  have hfirst : x∈S := hx.le
  have hlast : y∉S := by change ¬G.dist r y ≤ i; omega
  obtain ⟨e,_,ha,hb⟩ := w.exists_boundary_dart S hfirst hlast
  obtain ⟨hxy,hn⟩ := SimpleGraph.deleteEdges_adj.mp e.adj
  change G.dist r e.fst ≤ i at ha
  change ¬G.dist r e.snd ≤ i at hb
  have hd := hxy.diff_dist_adj (u := r)
  have h1 := hxl e.fst (by omega)
  have h2 := hyl e.snd (by omega)
  apply hn
  change s(e.fst,e.snd)∈({s(x,y)} : Set (Sym2 V))
  rw [h1,h2]; exact Set.mem_singleton _

theorem graph_geodesic_bridges_of_concentrated_complement {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hc : G.Connected) (d : ℕ) (v : Fin (d+1) → V)
    (hgeo : ∀ i j,G.dist (v i) (v j)=Nat.dist i.val j.val)
    (C B : Finset V) (hcover : ∀ x, x∉univ.image v → x∈C ∨ x∈B)
    (hsmall : ∀ x∈C, ∀ y∈C, G.dist x y ≤ 2) :
    ∃ E : Finset ℕ, E.card ≤ 2*B.card+6 ∧
      ∀ i : Fin d, i.val∉E → G.IsBridge s(v i.castSucc,v i.succ) := by
  classical
  let l := G.dist (v 0)
  let F := (C.image l) ∪ (B.image l)
  let E := F ∪ (F.image fun i => i-1)
  have hC : (C.image l).card ≤ 3 := by
    apply graph_geodesic_common_neighbor_at_most_three_nat_dist_le_two
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    have h1 := hc.dist_triangle (u := v 0) (v := x) (w := y)
    have h2 := hc.dist_triangle (u := v 0) (v := y) (w := x)
    have h3 := hsmall x hx y hy
    have h4 := hsmall y hy x hx
    dsimp only [l,Nat.dist]; omega
  have hF : F.card ≤ B.card+3 := by
    have h := card_union_le (C.image l) (B.image l)
    have hB := card_image_le (s := B) (f := l)
    change ((C.image l) ∪ (B.image l)).card ≤ _
    omega
  have hE : E.card ≤ 2*B.card+6 := by
    have h := card_union_le F (F.image fun i => i-1)
    have hB := card_image_le (s := F) (f := fun i => i-1)
    change (F ∪ (F.image fun i => i-1)).card ≤ _
    omega
  refine ⟨E,hE,?_⟩
  have level (j : Fin (d+1)) : l (v j)=j.val := by
    simpa only [l,Fin.val_zero,Nat.dist_zero_left] using hgeo 0 j
  have outside (x : V) (hx : x∉univ.image v) : l x∈F := by
    rcases hcover x hx with h|h
    · exact mem_union_left _ (mem_image_of_mem _ h)
    · exact mem_union_right _ (mem_image_of_mem _ h)
  have uniq (j : Fin (d+1)) (hj : j.val∉F) (x : V) (hx : l x=j.val) : x=v j := by
    by_cases hh : x∈univ.image v
    · obtain ⟨k,_,rfl⟩ := mem_image.mp hh
      exact congrArg v (Fin.ext ((level k).symm.trans hx))
    · exact (hj (hx ▸ outside x hh)).elim
  intro i hi
  have h₀ : i.val∉F := fun h => hi (mem_union_left _ h)
  have h₁ : i.val+1∉F := by
    intro h
    have hf := mem_image_of_mem (fun j : ℕ => j-1) h
    exact hi (mem_union_right _ (by simpa using hf))
  exact graph_singleton_distance_layers_bridge G (v 0) (v i.castSucc) (v i.succ) i
    (level i.castSucc) (level i.succ) (uniq i.castSucc h₀) (uniq i.succ h₁)
