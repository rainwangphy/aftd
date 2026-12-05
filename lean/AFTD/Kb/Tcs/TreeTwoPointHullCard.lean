import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.Support

/-!
# tree_two_point_hull_card

Topic: graphs   Node: 19ac6dbec071

Provenance: helper lemma. Ordered single-extra rank on the three-arm cores of arXiv:2612.02091v1, Appendix L.1.

In a finite tree the shortest-path hull of two specified vertices has the graph distance plus one vertices. The supporting three-point formula gives one plus the sum of the three distances from any vertex lying on all three pair geodesics.
-/

open Finset SimpleGraph

noncomputable def coreMetricInterval {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : V) : Finset V :=
  univ.filter fun x => G.dist a x + G.dist x b = G.dist a b

theorem core_interval_mem {V : Type*} [Fintype V] (G : SimpleGraph V) (a b x : V) :
    x ∈ coreMetricInterval G a b ↔ G.dist a x + G.dist x b=G.dist a b := by simp [coreMetricInterval]

theorem core_interval_support {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ht : G.IsTree) {a b : V} {p : G.Walk a b} (hp : p.IsPath) :
    coreMetricInterval G a b=p.support.toFinset := by
  ext x
  rw [core_interval_mem,List.mem_toFinset,tree_metric_path_support ht hp]

theorem core_interval_card {V : Type*} [Fintype V] (G : SimpleGraph V) (ht : G.IsTree) (a b : V) :
    (coreMetricInterval G a b).card=G.dist a b+1 := by
  classical
  obtain ⟨p,hp⟩ := ht.connected.exists_isPath a b
  rw [core_interval_support G ht hp,List.toFinset_card_of_nodup hp.support_nodup,
    Walk.length_support,tree_metric_path_length ht hp]

theorem core_interval_overlap_at_median {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ht : G.IsTree) (m a b : V) (h : G.dist a m+G.dist m b=G.dist a b) :
    coreMetricInterval G m a ∩ coreMetricInterval G m b={m} := by
  ext x
  rw [mem_inter,core_interval_mem,core_interval_mem,mem_singleton]
  constructor
  · rintro ⟨ha,hb⟩
    have tri := ht.connected.dist_triangle (u := a) (v := x) (w := b)
    rw [G.dist_comm (u := a) (v := x)] at tri
    rw [G.dist_comm (u := a) (v := m)] at h
    have hx : G.dist m x=0 := by omega
    exact (ht.connected.dist_eq_zero_iff.mp hx).symm
  · rintro rfl; simp

theorem tree_three_point_median_hull {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ht : G.IsTree) (m a b c : V)
    (hab : G.dist a m+G.dist m b=G.dist a b)
    (hac : G.dist a m+G.dist m c=G.dist a c)
    (hbc : G.dist b m+G.dist m c=G.dist b c) :
    (tree_metric_hull G {a,b,c}).card=1+G.dist m a+G.dist m b+G.dist m c := by
  classical
  let U := coreMetricInterval G m a ∪ coreMetricInterval G m b ∪ coreMetricInterval G m c
  have eq_ : tree_metric_hull G {a,b,c}=U := by
    have mm (v : V) : m∈coreMetricInterval G m v := (core_interval_mem ..).mpr (by simp)
    have end_ (v : V) : v∈coreMetricInterval G m v := (core_interval_mem ..).mpr (by simp)
    have incl : ∀ v ∈ ({a,b,c}:Finset V), coreMetricInterval G m v ⊆ U := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> dsimp [U] <;> grind
    have cov : ∀ v ∈ U, ∃ z ∈ ({a,b,c}:Finset V), v∈coreMetricInterval G m z := by
      intro v hv
      rcases mem_union.mp hv with hab'|hc
      · rcases mem_union.mp hab' with ha|hb
        · exact ⟨a,by simp,ha⟩
        · exact ⟨b,by simp,hb⟩
      · exact ⟨c,by simp,hc⟩
    have co : (G.induce (U : Set V)).Connected := by
      apply G.induce_connected_of_patches m (incl a (by simp) (mm a))
      intro x hx
      obtain ⟨z,hz,hxz⟩ := cov x hx
      obtain ⟨p,hp⟩ := ht.connected.exists_isPath m z
      refine ⟨{v | v ∈ p.support},fun v hv => incl z hz ((core_interval_mem ..).mpr ((tree_metric_path_support ht hp).mp hv)),
        p.start_mem_support,(tree_metric_path_support ht hp).mpr ((core_interval_mem ..).mp hxz),?_⟩
      exact p.connected_induce_support _ _
    apply Finset.Subset.antisymm (tree_metric_hull_le_connected ht co (fun x hx => incl x hx (end_ x)))
    intro x hx
    obtain ⟨z,hz,hxz⟩ := cov x hx
    have hm : m∈tree_metric_hull G ({a,b,c}:Finset V) := tree_metric_hull_mem.mpr ⟨a,by simp,b,by simp,hab⟩
    exact tree_connected_interval ht (tree_metric_hull_connected ht (by simp)) hm
      (tree_metric_hull_extensive G _ hz) ((core_interval_mem ..).mp hxz)
  rw [eq_]
  have ab := core_interval_overlap_at_median G ht m a b hab
  have ac := core_interval_overlap_at_median G ht m a c hac
  have bc := core_interval_overlap_at_median G ht m b c hbc
  have u := card_union_add_card_inter (coreMetricInterval G m a) (coreMetricInterval G m b)
  have v := card_union_add_card_inter (coreMetricInterval G m a ∪ coreMetricInterval G m b) (coreMetricInterval G m c)
  rw [ab,card_singleton,core_interval_card G ht,core_interval_card G ht] at u
  rw [union_inter_distrib_right,ac,bc,union_idempotent,card_singleton,core_interval_card G ht] at v
  unfold U
  omega

open Finset SimpleGraph in
theorem tree_two_point_hull_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ht : G.IsTree) (a b : V) : (tree_metric_hull G {a,b}).card=G.dist a b+1 := by
  have h := tree_three_point_median_hull G ht b a b b (by simp) (by simp) (by simp)
  simpa [G.dist_comm (u := b) (v := a),Nat.add_comm] using h
