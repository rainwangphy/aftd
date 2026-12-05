import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull

/-!
# tree_edge_separated_rooted_span_charge

Topic: graphs   Node: 2bc0a5c2ce36

Provenance: helper lemma. Metric-tree hull and terminal flag reductions for the fixed-core reconstruction question, arXiv:2612.02091v1, Conjecture 4.4 and Corollary 4.6.

For two nonempty sets in a finite tree separated by an edge p--h in every cross distance, the hull of their union is the union of their two rooted hulls at the ends of that edge. If the rooted hulls are disjoint, the span charge of their union is the sum of their charges. The charge is a constant M per vertex plus the count of attachment labels there.
-/

open Finset SimpleGraph

namespace SaturatedCutMetric

theorem hull_mono {V : Type*} [Fintype V] (G : SimpleGraph V) {S T : Finset V} (h : S⊆T) :
    tree_metric_hull G S ⊆ tree_metric_hull G T := by
  intro z hz
  obtain ⟨x,hx,y,hy,hh⟩ := tree_metric_hull_mem.mp hz
  exact tree_metric_hull_mem.mpr ⟨x,h hx,y,h hy,hh⟩

noncomputable def rootHull {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V) (S : Finset V) := tree_metric_hull G (insert x S)

theorem split {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ht : G.IsTree)
    (p h : V) (he : G.Adj p h) (U W : Finset V) (hu : U.Nonempty) (hw : W.Nonempty)
    (sep : ∀ x∈U,∀ y∈W,G.dist x y=G.dist x p+1+G.dist h y) :
    tree_metric_hull G (U∪W) = rootHull G p U ∪ rootHull G h W := by
  classical
  let K := tree_metric_hull G (U∪W)
  have hconn : (G.induce (K : Set V)).Connected := tree_metric_hull_connected ht (hu.mono subset_union_left)
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hw
  have edge := dist_eq_one_iff_adj.mpr he
  have d1 := ht.connected.dist_triangle (u := x) (v := p) (w := y)
  have d2 := ht.connected.dist_triangle (u := p) (v := h) (w := y)
  have d3 := ht.connected.dist_triangle (u := x) (v := h) (w := y)
  have d4 := ht.connected.dist_triangle (u := x) (v := p) (w := h)
  have hh := sep x hx y hy
  have hpK : p∈K := tree_metric_hull_mem.mpr ⟨x,mem_union_left _ hx,y,mem_union_right _ hy,by omega⟩
  have hhK : h∈K := tree_metric_hull_mem.mpr ⟨x,mem_union_left _ hx,y,mem_union_right _ hy,by omega⟩
  have usub : U⊆K := subset_union_left.trans (tree_metric_hull_extensive G _)
  have wsub : W⊆K := subset_union_right.trans (tree_metric_hull_extensive G _)
  have r1 := tree_metric_hull_le_connected ht hconn (s := insert p U) (insert_subset hpK usub)
  have r2 := tree_metric_hull_le_connected ht hconn (s := insert h W) (insert_subset hhK wsub)
  apply Subset.antisymm _ (union_subset r1 r2)
  have p' : p ∈ rootHull G p U := tree_metric_hull_extensive G _ (mem_insert_self ..)
  have h' : h ∈ rootHull G h W := tree_metric_hull_extensive G _ (mem_insert_self ..)
  have c1 := tree_metric_hull_connected ht (insert_nonempty p U)
  have c2 := tree_metric_hull_connected ht (insert_nonempty h W)
  have con := G.connected_induce_union c1.preconnected c2.preconnected p' h' he
  have hab : U ∪ W ⊆ rootHull G p U ∪ rootHull G h W :=
    union_subset_union ((subset_insert ..).trans (tree_metric_hull_extensive G _))
      ((subset_insert ..).trans (tree_metric_hull_extensive G _))
  have con' : (G.induce ((rootHull G p U ∪ rootHull G h W : Finset V) : Set V)).Connected := by
    rw [coe_union]; exact con
  exact tree_metric_hull_le_connected ht con' (s := U∪W) hab

noncomputable def charge {V I : Type*} [Fintype I] [DecidableEq V]
    (a : I → V) (M : ℕ) (H : Finset V) : ℕ := M*H.card+(univ.filter fun i => a i ∈ H).card

theorem charge_union {V I : Type*} [Fintype I] [DecidableEq V] (a : I → V) (M : ℕ)
    (H K : Finset V) (h : Disjoint H K) : charge a M (H∪K)=charge a M H+charge a M K := by
  classical
  unfold charge
  have hh : univ.filter (fun i => a i∈H∪K) =
      (univ.filter fun i => a i∈H) ∪ (univ.filter fun i => a i∈K) := by ext i; simp
  have hd : Disjoint (univ.filter fun i => a i∈H) (univ.filter fun i => a i∈K) := by
    exact disjoint_left.mpr fun i h1 h2 => disjoint_left.mp h (mem_filter.mp h1).2 (mem_filter.mp h2).2
  rw [hh,card_union_of_disjoint h,card_union_of_disjoint hd,Nat.mul_add]
  omega

end SaturatedCutMetric

open Finset SimpleGraph SaturatedCutMetric in
theorem tree_edge_separated_rooted_span_charge {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V]
    (G : SimpleGraph V) (ht : G.IsTree) (p h : V) (he : G.Adj p h)
    (A B : Finset V) (hp : p∈tree_metric_hull G A) (hh : h∈tree_metric_hull G B)
    (hdis : Disjoint (tree_metric_hull G A) (tree_metric_hull G B))
    (sep : ∀ x∈A,∀ y∈B,G.dist x y=G.dist x p+1+G.dist h y)
    (U W : Finset V) (hu : U.Nonempty) (hw : W.Nonempty) (uA : U⊆A) (wB : W⊆B)
    (a : I → V) (M : ℕ) :
    charge a M (tree_metric_hull G (U∪W)) = charge a M (rootHull G p U)+charge a M (rootHull G h W) := by
  classical
  have root_sub {r : V} {X Y : Finset V} (xy : X⊆Y) (xr : r∈tree_metric_hull G Y) (hY : Y.Nonempty) :
      rootHull G r X ⊆ tree_metric_hull G Y :=
    tree_metric_hull_le_connected ht (tree_metric_hull_connected ht hY)
      (insert_subset xr (xy.trans (tree_metric_hull_extensive G Y)))
  rw [split G ht p h he U W hu hw (fun x hx y hy => sep x (uA hx) y (wB hy))]
  exact charge_union a M _ _ (hdis.mono (root_sub uA hp (hu.mono uA)) (root_sub wB hh (hw.mono wB)))
