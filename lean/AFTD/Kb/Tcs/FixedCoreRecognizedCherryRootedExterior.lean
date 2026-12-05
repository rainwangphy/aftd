import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.TreeTwoPointHullCard
import AFTD.Kb.Tcs.LeafFirstStepDistance
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.Support

/-!
# fixed_core_recognized_cherry_rooted_exterior

Topic: graphs   Node: b66984e5dbe3

Provenance: helper lemma. Identifiable cherry continuation in the fixed-core question arXiv:2612.02091v1, Conjecture 4.4, using its Corollary 4.6.

On a known finite core, let two leaf placements have equal original length-record laws and cover all terminals. Suppose a common pair of hull cardinality and attached mass singles out exactly one two-terminal subset in each placement and its terminals have a common neighbor in each. For every k and every pair of integer values, the numbers of k-subsets of the remaining terminals with those rooted outside-hull vertex and mass counts agree. The rooted hull starts at the common neighbor and excludes that neighbor itself.
-/

open SimpleGraph Finset

namespace CherryContinuation

noncomputable def markedCount {V L : Type*} [Fintype L] [DecidableEq V]
    (a : L → V) (H : Finset V) : ℕ := (univ.filter (fun i => a i ∈ H)).card

noncomputable def rootedIncrement {v m q : ℕ} (G : SimpleGraph (Fin v))
    (t : Fin q ↪ Fin v) (a : Fin m → Fin v) (p : Fin v) (S : Finset (Fin q)) : ℕ × ℕ :=
    let H := (tree_metric_hull G (insert p (S.image t))).erase p
    (H.card,markedCount a H)

private theorem rooted_hull {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ht : G.IsTree) (S : Finset V) (r : V) (hr : r ∈ S) :
    tree_metric_hull G S = S.biUnion (coreMetricInterval G r) := by
  classical
  let T := S.biUnion (coreMetricInterval G r)
  have hsub : S ⊆ T := fun x hx => mem_biUnion.mpr ⟨x,hx,(core_interval_mem ..).mpr (by simp)⟩
  have hconn : (G.induce (T : Set V)).Connected := by
    apply G.induce_connected_of_patches r (hsub hr)
    intro y hy
    obtain ⟨z,hz,hzy⟩ := mem_biUnion.mp hy
    obtain ⟨p,hp⟩ := ht.connected.exists_isPath r z
    refine ⟨{w | w ∈ p.support},fun w hw =>
      mem_biUnion.mpr ⟨z,hz,(core_interval_mem ..).mpr ((tree_metric_path_support ht hp).mp hw)⟩,
      p.start_mem_support, (tree_metric_path_support ht hp).mpr ((core_interval_mem ..).mp hzy),?_⟩
    exact p.connected_induce_support _ _
  apply Finset.Subset.antisymm (tree_metric_hull_le_connected ht hconn hsub)
  intro y hy
  obtain ⟨z,hz,hzy⟩ := mem_biUnion.mp hy
  exact tree_metric_hull_mem.mpr ⟨r,hr,z,hz,(core_interval_mem ..).mp hzy⟩

private theorem adj_segment {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (ht : G.IsTree) {p v : V} (h : G.Adj p v) : coreMetricInterval G p v={p,v} := by
  ext z
  rw [core_interval_mem,dist_eq_one_iff_adj.mpr h]
  constructor
  · intro hz
    have hh : G.dist p z=0 ∨ G.dist z v=0 := by omega
    rcases hh with hh|hh
    · simpa [(ht.connected.dist_eq_zero_iff.mp hh).symm]
    · simp [ht.connected.dist_eq_zero_iff.mp hh]
  · intro hz
    rcases mem_insert.mp hz with rfl|hz
    · simpa using dist_eq_one_iff_adj.mpr h
    · rw [mem_singleton.mp hz]; simpa using dist_eq_one_iff_adj.mpr h

private theorem hull_leaf_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ht : G.IsTree) (u v p : V) (hu : G.degree u=1)
    (up : G.Adj u p) (vp : G.Adj v p) (hne : u≠v) (R : Finset V) :
    tree_metric_hull G (insert u (insert v R)) = insert u (insert v (tree_metric_hull G (insert p R))) := by
  classical
  have huv := leaf_first_step_distance G ht.connected u p v hu up hne
  have hp : p ∈ tree_metric_hull G (insert u (insert v R)) := by
    apply tree_metric_hull_mem.mpr
    exact ⟨u,mem_insert_self ..,v,mem_insert_of_mem (mem_insert_self ..),by rw [dist_eq_one_iff_adj.mpr up,huv]⟩
  rw [← (tree_metric_hull_insert_iff ht).mpr hp,rooted_hull G ht _ p (mem_insert_self ..),
    rooted_hull G ht (insert p R) p (mem_insert_self ..)]
  simp only [biUnion_insert,adj_segment ht up.symm,adj_segment ht vp.symm]
  ext z
  simp only [mem_insert,mem_singleton,mem_union]
  have hp0 : p ∈ coreMetricInterval G p p := (core_interval_mem ..).mpr (by simp)
  by_cases hz : z=p
  · simp [hz,hp0]
  · tauto

private theorem count_union {V L : Type*} [Fintype L] [DecidableEq V] (a : L → V)
    {S T : Finset V} (h : Disjoint S T) : markedCount a (S∪T)=markedCount a S+markedCount a T := by
  classical
  unfold markedCount
  have he : (univ.filter fun i => a i∈S∪T) = (univ.filter fun i => a i∈S) ∪ (univ.filter fun i => a i∈T) := by
    ext x; simp
  apply he ▸ card_union_of_disjoint _
  exact Finset.disjoint_left.mpr (fun x ha hb => Finset.disjoint_left.mp h (mem_filter.mp ha).2 (mem_filter.mp hb).2)

private theorem split_pair {v m q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (ht : G.IsTree) (t : Fin q ↪ Fin v) (a : Fin m → Fin v) (i j : Fin q) (p : Fin v)
    (hne : i≠j) (hi : G.degree (t i)=1) (hj : G.degree (t j)=1)
    (hip : G.Adj (t i) p) (hjp : G.Adj (t j) p) (R : Finset (Fin q))
    (hR : R ⊆ univ \ {i,j}) :
    RecognizedSeed.obs G t a ({i,j} ∪ R) = RecognizedSeed.obs G t a {i,j} + rootedIncrement G t a p R := by
  classical
  let H := tree_metric_hull G (insert p (R.image t))
  have hpH : p∈H := tree_metric_hull_extensive G _ (mem_insert_self ..)
  have htinj : t i≠t j := fun h => hne (t.injective h)
  have hnone (k : Fin q) (hk : k∈({i,j} : Finset (Fin q))) (hd : G.degree (t k)=1)
      (hp : G.Adj (t k) p) : t k∉H := by
    intro hh
    obtain he|he := mem_insert.mp ((tree_metric_hull_terminal_iff ht _ hd).mp hh)
    · exact hp.ne he
    · obtain ⟨r,hr,he⟩ := mem_image.mp he
      exact (mem_sdiff.mp (hR hr)).2 ((t.injective he).symm ▸ hk)
  have hiH := hnone i (mem_insert_self ..) hi hip
  have hjH := hnone j (mem_insert_of_mem (mem_singleton_self _)) hj hjp
  let B : Finset (Fin v) := {t i,t j,p}
  have hdis : Disjoint B (H.erase p) := by
    apply Finset.disjoint_left.mpr
    intro z hz hm
    simp only [B,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact hiH (mem_erase.mp hm).2
    · exact hjH (mem_erase.mp hm).2
    · exact (mem_erase.mp hm).1 rfl
  have he : tree_metric_hull G (({i,j} ∪ R).image t)=B∪H.erase p := by
    rw [image_union,image_insert,image_singleton]
    rw [insert_union, singleton_union]
    rw [hull_leaf_pair G ht _ _ p hi hip hjp htinj]
    ext z
    by_cases hpz : z=p <;> simp [B,H,hpz,hpH,or_assoc,or_left_comm,or_comm]
  have hbase : tree_metric_hull G (({i,j} : Finset (Fin q)).image t)=B := by
    rw [image_insert,image_singleton]
    have hc := hull_leaf_pair G ht _ _ p hi hip hjp htinj ∅
    have hpoint : tree_metric_hull G {p}={p} := by
      ext z
      rw [tree_metric_hull_mem]
      simp only [mem_singleton,exists_eq_left,SimpleGraph.dist_self]
      constructor
      · intro h
        exact (ht.connected.dist_eq_zero_iff.mp (by omega : G.dist p z=0)).symm
      · rintro rfl; simp
    simpa [B,hpoint] using hc
  change (_,markedCount a _) = (_,markedCount a _) + (_,markedCount a _)
  simp only [he,hbase,Prod.mk_add_mk,card_union_of_disjoint hdis,count_union a hdis]
  rfl
  
end CherryContinuation

open Finset SimpleGraph CherryContinuation RecognizedSeed in
theorem fixed_core_recognized_cherry_rooted_exterior {v m q : ℕ} (hv : 2≤v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x, G.degree x=1 ↔ ∃ i,t i=x)
    (a b : Fin m → Fin v) (ha : ∀ z, ∃ i,a i=t z) (hb : ∀ z, ∃ i,b i=t z)
    (hlaw : ∀ w, fixed_core_record_count G a w=fixed_core_record_count G b w)
    (i j r s : Fin q) (p h : Fin v) (hi : i≠j) (hr : r≠s)
    (hip : G.Adj (t i) p) (hjp : G.Adj (t j) p) (hrh : G.Adj (t r) h) (hsh : G.Adj (t s) h)
    (tag : ℕ × ℕ)
    (recA : ∀ S : Finset (Fin q), S.card=2 → (obs G t a S=tag ↔ S={i,j}))
    (recB : ∀ S : Finset (Fin q), S.card=2 → (obs G t b S=tag ↔ S={r,s})) :
    ∀ k u, (((univ\{i,j}).powersetCard k).filter fun R => rootedIncrement G t a p R=u).card =
      (((univ\{r,s}).powersetCard k).filter fun R => rootedIncrement G t b h R=u).card := by
  classical
  have hcardA : ({i,j} : Finset _).card=2 := by simp [hi]
  have hcardB : ({r,s} : Finset _).card=2 := by simp [hr]
  have hde (z : Fin q) := (henum (t z)).mpr ⟨z,rfl⟩
  have eqA := (recA _ hcardA).mpr rfl
  have eqB := (recB _ hcardB).mpr rfl
  intro k u
  have H := fixed_core_recognized_seed_extension_law hv G ht t henum a b ha hb hlaw
    {i,j} {r,s} 2 (by decide) hcardA hcardB tag recA recB k (tag+u)
  have conv (A : Finset (Fin q)) (f g : Finset (Fin q) → ℕ × ℕ)
      (hf : ∀ R, R ⊆ univ\A → f R=tag+g R) :
      (((univ\A).powersetCard k).filter (fun R => f R=tag+u)) =
      (((univ\A).powersetCard k).filter (fun R => g R=u)) := by
    apply filter_congr
    intro R hR
    rw [hf R (mem_powersetCard.mp hR).1,add_right_inj]
  rw [conv {i,j} (fun R => obs G t a ({i,j} ∪ R)) (rootedIncrement G t a p)
        (fun R hR => (split_pair G ht t a i j p hi (hde i) (hde j) hip hjp R hR).trans (by rw [eqA])),
      conv {r,s} (fun R => obs G t b ({r,s} ∪ R)) (rootedIncrement G t b h)
        (fun R hR => (split_pair G ht t b r s h hr (hde r) (hde s) hrh hsh R hR).trans (by rw [eqB]))] at H
  exact H
