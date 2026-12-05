import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.Support

/-!
# reduced_tree_side_is_terminal_hull

Topic: graphs   Node: b3d03d4d8f91

Provenance: helper lemma. Geometric cut recognition for the reduced cores of arXiv:2612.02091v1, Conjecture 4.4.

For every edge from c to p of a finite tree in which each vertex has degree one or at least three, the whole component on the p side of the edge is exactly the metric hull of the original terminal vertices lying on that side. Membership in the oriented side says that the distance to c is one more than the distance to p.
-/

open Finset SimpleGraph
namespace OrientedTreeSide

noncomputable def side {V} [Fintype V] (G : SimpleGraph V) (c p : V) : Finset V :=
  univ.filter (fun x => G.dist x c=G.dist x p+1)

theorem mem_side {V} [Fintype V] (G : SimpleGraph V) (c p x : V) :
    x∈side G c p ↔ G.dist x c=G.dist x p+1 := by simp [side]

theorem top_mem {V} [Fintype V] (G : SimpleGraph V) {c p : V} (e : G.Adj c p) : p∈side G c p := by
  rw [mem_side,SimpleGraph.dist_self,dist_eq_one_iff_adj.mpr e.symm]

theorem side_compl {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ht : G.IsTree) {c p : V} (e : G.Adj c p) :
    (side G c p)ᶜ=side G p c := by
  ext x
  rw [mem_compl,mem_side,mem_side]
  have h := ht.dist_eq_dist_add_one_of_adj x e
  omega

private theorem segment_inside {V} [Fintype V] (G : SimpleGraph V) (ht : G.IsTree) {c p x z : V}
    (e : G.Adj c p) (hx : x∈side G c p) (hz : G.dist x z+G.dist z p=G.dist x p) : z∈side G c p := by
  have s := (mem_side ..).mp hx
  have aa := ht.connected.dist_triangle (u := x) (v := z) (w := c)
  have bb := ht.connected.dist_triangle (u := z) (v := p) (w := c)
  rw [dist_eq_one_iff_adj.mpr e.symm] at bb
  rw [mem_side]; omega

theorem distance_across {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ht : G.IsTree) {c p x y : V}
    (e : G.Adj c p) (hx : x∈side G c p) (hy : y∈side G p c) :
    G.dist x y = G.dist x p+1+G.dist c y := by
  obtain ⟨u,hu⟩ := ht.connected.exists_isPath x p
  obtain ⟨w,hw⟩ := ht.connected.exists_isPath c y
  have hsep : List.Disjoint u.support w.support := by
    intro z zu zw
    have left := segment_inside G ht e hx ((tree_metric_path_support ht hu).mp zu)
    have right := segment_inside G ht e.symm hy (z := z) (by
      have h := (tree_metric_path_support ht hw).mp zw
      simpa only [G.dist_comm (u := y) (v := z),G.dist_comm (u := z) (v := c),G.dist_comm (u := y) (v := c),add_comm] using h)
    rw [←side_compl G ht e] at right
    exact (mem_compl.mp right) left
  have hp : (u.append (w.cons e.symm)).IsPath := by
    rw [Walk.isPath_def,Walk.support_append,Walk.support_cons,List.tail_cons,List.nodup_append']
    exact ⟨hu.support_nodup,hw.support_nodup,hsep⟩
  have h := tree_metric_path_length ht hp
  rw [Walk.length_append,Walk.length_cons,tree_metric_path_length ht hu,tree_metric_path_length ht hw] at h
  omega

theorem crossing_adj {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ht : G.IsTree) {c p x y : V}
    (e : G.Adj c p) (hx : x∈side G c p) (hy : y∉side G c p) (hxy : G.Adj x y) :
    x=p ∧ y=c := by
  have hside := mem_compl.mpr hy
  rw [side_compl G ht e] at hside
  have d := distance_across G ht e hx hside
  rw [dist_eq_one_iff_adj.mpr hxy] at d
  exact ⟨ht.connected.dist_eq_zero_iff.mp (by omega), (ht.connected.dist_eq_zero_iff.mp (by omega : G.dist c y=0)).symm⟩

section
variable {V : Type*} {T : SimpleGraph V}
theorem lower_neighbor (hT : T.IsTree) (o : V) {v : V} (h : o ≠ v) :
    ∃ w, T.Adj v w ∧ T.dist o w + 1 = T.dist o v := by
  obtain ⟨p,hp⟩ := hT.connected.exists_walk_length_eq_dist v o
  cases p with
  | nil => exact False.elim (h rfl)
  | cons e q =>
    refine ⟨_,e,?_⟩
    have hl := T.dist_le q
    have hd := hT.dist_eq_dist_add_one_of_adj o e
    rw [T.dist_comm (v := o)] at hl hp
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

theorem lower_unique (hT : T.IsTree) (o : V) {v x y : V} (hx : T.Adj v x)
    (hy : T.Adj v y) (hxd : T.dist o x + 1 = T.dist o v)
    (hyd : T.dist o y + 1 = T.dist o v) : x = y := by
  obtain ⟨p,hp⟩ := hT.connected.exists_walk_length_eq_dist x o
  obtain ⟨q,hq⟩ := hT.connected.exists_walk_length_eq_dist y o
  have plen : (p.cons hx).length = T.dist v o := by
    simp only [SimpleGraph.Walk.length_cons,hp]; simpa only [T.dist_comm (u := o)] using hxd
  have qlen : (q.cons hy).length = T.dist v o := by
    simp only [SimpleGraph.Walk.length_cons,hq]; simpa only [T.dist_comm (u := o)] using hyd
  have eq := hT.isAcyclic.path_unique
    ⟨p.cons hx,(p.cons hx).isPath_of_length_eq_dist plen⟩
    ⟨q.cons hy,(q.cons hy).isPath_of_length_eq_dist qlen⟩
  simpa only [SimpleGraph.Walk.snd_cons] using congrArg SimpleGraph.Walk.snd (congrArg Subtype.val eq)

end

theorem child_disjoint {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ht : G.IsTree) {p u w : V}
    (eu : G.Adj p u) (ew : G.Adj p w) (ne : u≠w) : Disjoint (side G p u) (side G p w) := by
  apply Finset.disjoint_left.mpr
  intro x xu xw
  exact ne (lower_unique ht x eu ew ((mem_side ..).mp xu).symm ((mem_side ..).mp xw).symm)

theorem children_partition {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.IsTree) {c p : V} (e : G.Adj c p) :
    side G c p=insert p (((G.neighborFinset p).erase c).biUnion (fun u => side G p u)) := by
  ext x
  simp only [mem_insert,mem_biUnion,mem_erase,mem_neighborFinset]
  constructor
  · intro hx
    by_cases ne : x=p
    · exact Or.inl ne
    · obtain ⟨u,eu,du⟩ := lower_neighbor ht x ne
      have dc := (mem_side ..).mp hx
      exact Or.inr ⟨u,⟨fun uc => by subst u; omega,eu⟩,(mem_side ..).mpr du.symm⟩
  · rintro (rfl|⟨u,⟨ne,eu⟩,xu⟩)
    · exact top_mem G e
    · have h := ht.dist_eq_dist_add_one_of_adj x e
      have du := (mem_side ..).mp xu
      rcases h with h|h
      · exact (mem_side ..).mpr h
      · exact False.elim (ne (lower_unique ht x eu e.symm du.symm h.symm))

end OrientedTreeSide

open OrientedTreeSide in
theorem tree_oriented_edge_side_distance {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ht : G.IsTree) {c p x y : V} (e : G.Adj c p) (hx : x∈side G c p) (hy : y∈side G p c) :
    G.dist x y = G.dist x p+1+G.dist c y := by exact distance_across G ht e hx hy


open Finset SimpleGraph OrientedTreeSide
namespace ReducedSide

theorem downstream {V} [Fintype V] (G : SimpleGraph V) (ht : G.IsTree) {c p x z : V}
    (e : G.Adj c p) (hx : x∈side G c p) (hz : G.dist z c=G.dist z x+G.dist x c) : z∈side G c p := by
  have d := (mem_side ..).mp hx
  have h1 := ht.connected.dist_triangle (u := z) (v := x) (w := p)
  have h2 := ht.connected.dist_triangle (u := z) (v := p) (w := c)
  rw [dist_eq_one_iff_adj.mpr e.symm] at h2
  rw [mem_side]; omega

theorem terminal_exists {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.IsTree) {c p : V} (e : G.Adj c p) : ∃ x∈side G c p,G.degree x=1 := by
  classical
  obtain ⟨x,hx,max_⟩ := (side G c p).exists_max_image (fun z => G.dist z c) ⟨p,top_mem G e⟩
  have cx : c≠x := by rintro rfl; simpa [mem_side] using hx
  obtain ⟨u,hu,du⟩ := lower_neighbor ht c cx
  refine ⟨x,hx,degree_eq_one_iff_existsUnique_adj.mpr ⟨u,hu,?_⟩⟩
  intro w hw
  rcases ht.dist_eq_dist_add_one_of_adj c hw with dl|dg
  · exact lower_unique ht c hw hu dl.symm du
  · have wa : w∈side G c p := downstream G ht e hx (by
      rw [dist_eq_one_iff_adj.mpr hw.symm,G.dist_comm (u := w),G.dist_comm (u := x)]
      omega)
    have mx := max_ w wa
    rw [G.dist_comm (v := c),G.dist_comm (u := x)] at mx
    omega

theorem hull_inside {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ht : G.IsTree) {c p : V}
    (e : G.Adj c p) {S : Finset V} (h : S⊆side G c p) : tree_metric_hull G S⊆side G c p := by
  intro z hz
  obtain ⟨x,hx,y,hy,d⟩ := tree_metric_hull_mem.mp hz
  by_contra hnot
  have other : z∈side G p c := (side_compl G ht e) ▸ mem_compl.mpr hnot
  have a := distance_across G ht e (h hx) other
  have b := distance_across G ht e (h hy) other
  have c0 := ht.connected.dist_triangle (u := x) (v := p) (w := y)
  rw [G.dist_comm (u := z) (v := y)] at d
  rw [G.dist_comm (u := p) (v := y)] at c0
  omega

theorem side_below {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ht : G.IsTree) {c p x u : V}
    (e : G.Adj c p) (exu : G.Adj x u) (hx : x∈side G c p) (cu : c∉side G x u) :
    side G x u⊆side G c p := by
  intro z hz
  have c' : c∈side G u x := side_compl G ht exu ▸ mem_compl.mpr cu
  have d := distance_across G ht exu hz c'
  have xz := (mem_side ..).mp hz
  exact downstream G ht e hx (by omega)

end ReducedSide

open Finset SimpleGraph OrientedTreeSide ReducedSide in
theorem reduced_tree_side_is_terminal_hull {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.IsTree) (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x) (c p : V) (e : G.Adj c p) :
    tree_metric_hull G ((side G c p).filter (fun x => G.degree x=1))=side G c p := by
  classical
  apply Subset.antisymm (hull_inside G ht e (filter_subset ..))
  intro x hx
  rcases reg x with leaf|internal
  · exact tree_metric_hull_extensive G _ (mem_filter.mpr ⟨hx,leaf⟩)
  have cx : c≠x := by rintro rfl; simpa [mem_side] using hx
  obtain ⟨z,ez,dz⟩ := lower_neighbor ht c cx
  have erase := card_erase_of_mem ((G.mem_neighborFinset x z).mpr ez)
  rw [card_neighborFinset_eq_degree] at erase
  obtain ⟨u,hu,w,hw,ne⟩ := one_lt_card.mp (by omega : 1<((G.neighborFinset x).erase z).card)
  have dirs (j) (hj : j∈(G.neighborFinset x).erase z) : G.Adj x j ∧ c∉side G x j := by
    have ej := (G.mem_neighborFinset x j).mp (mem_erase.mp hj).2
    exact ⟨ej,fun hh => (mem_erase.mp hj).1 (lower_unique ht c ej ez ((mem_side ..).mp hh).symm dz)⟩
  obtain ⟨u',uIn,ul⟩ := terminal_exists G ht (dirs u hu).1
  obtain ⟨w',wIn,wl⟩ := terminal_exists G ht (dirs w hw).1
  have inU := side_below G ht e (dirs u hu).1 hx (dirs u hu).2 uIn
  have inW := side_below G ht e (dirs w hw).1 hx (dirs w hw).2 wIn
  have dis := child_disjoint G ht (dirs u hu).1 (dirs w hw).1 ne
  have wout : w'∈side G u x := side_compl G ht (dirs u hu).1 ▸
    mem_compl.mpr (fun hit => Finset.disjoint_left.mp dis hit wIn)
  have d := distance_across G ht (dirs u hu).1 uIn wout
  have du := (mem_side ..).mp uIn
  exact tree_metric_hull_mem.mpr ⟨u',mem_filter.mpr ⟨inU,ul⟩,w',mem_filter.mpr ⟨inW,wl⟩,by omega⟩
