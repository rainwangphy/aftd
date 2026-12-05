import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull

/-!
# tree_metric_hull_of_all_terminals

Topic: graphs   Node: db34a6b53749

Provenance: helper lemma. Finite extraction of the terminal mass flags in arXiv:2612.02091v1, Corollary 4.6.

In a finite tree, the shortest-path hull of a nonempty set containing every vertex of degree one is the full vertex set.
-/

open Finset SimpleGraph

open Finset SimpleGraph in
theorem tree_metric_hull_of_all_terminals {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ht : G.IsTree) {s : Finset V} (hs : s.Nonempty)
    (hterm : ∀ x, G.degree x = 1 → x ∈ s) : tree_metric_hull G s = univ := by
  classical
  let H := tree_metric_hull G s
  obtain ⟨u,hu⟩ := hs
  have huH : u ∈ H := tree_metric_hull_extensive G s hu
  have hc := tree_metric_hull_connected ht (show s.Nonempty from ⟨u,hu⟩)
  by_contra hne
  have hm : (univ.filter fun x : V => x ∉ H).Nonempty := by
    by_contra! hbad
    apply hne
    apply eq_univ_of_forall
    intro x
    by_contra hx
    have hmem : x ∈ univ.filter (fun z : V => z ∉ H) := mem_filter.mpr ⟨mem_univ _,hx⟩
    rw [hbad] at hmem
    exact notMem_empty _ hmem
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (G.dist u) hm
  have hvH := (mem_filter.mp hv).2
  have huv : u ≠ v := fun h => hvH (h ▸ huH)
  obtain ⟨p,hp⟩ := ht.connected.exists_isPath u v
  have hdeg : G.degree v = 1 := by
    rw [degree_eq_one_iff_existsUnique_adj]
    refine ⟨p.penultimate,(p.adj_penultimate (Walk.not_nil_of_ne huv)).symm,?_⟩
    intro w hw
    by_contra hwp
    have hwout : w ∉ p.support := fun h => hwp (ht.isAcyclic.eq_penultimate_of_adj_end hp hw h)
    have hp' := hp.concat hwout hw
    have hlen := tree_metric_path_length ht hp'
    rw [Walk.length_concat,tree_metric_path_length ht hp] at hlen
    have hv' : v ∈ (p.concat hw).support := p.support_subset_support_concat hw p.end_mem_support
    have hnH : w ∉ H := fun hwH => hvH (tree_connected_interval ht hc huH hwH
      ((tree_metric_path_support ht hp').mp hv'))
    have := hmax w (mem_filter.mpr ⟨mem_univ _,hnH⟩)
    omega
  exact hvH (tree_metric_hull_extensive G s (hterm _ hdeg))
