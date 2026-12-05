import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreLeafSpan
import AFTD.Kb.Tcs.Support

/-!
# fixed_core_leaf_span_metric_hull

Topic: graphs   Node: 65d47f1cbc7b

Provenance: helper lemma. Finite extraction of the terminal mass flags in arXiv:2612.02091v1, Corollary 4.6.

On any known finite unit-edge tree, with any placement of labelled leaves and any permutation, the source length statistic for j between two and the number of labels equals j plus the number of vertices in the union of the pairwise shortest paths between sampled attachment sites, minus one from the hull size.
-/

open Finset SimpleGraph

noncomputable def tree_metric_hull {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) : Finset V := by
  classical
  exact univ.filter (fun x => ∃ u ∈ s, ∃ v ∈ s, G.dist u x + G.dist x v = G.dist u v)

theorem tree_metric_hull_mem {V : Type*} [Fintype V] {G : SimpleGraph V} {s : Finset V} {x : V} :
    x ∈ tree_metric_hull G s ↔ ∃ u ∈ s, ∃ v ∈ s, G.dist u x + G.dist x v = G.dist u v := by
  classical
  simp [tree_metric_hull]

theorem tree_metric_path_length {V : Type*} {G : SimpleGraph V} (ht : G.IsTree)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q,hq,h⟩ := ht.connected.exists_path_of_dist u v
  have e := (ht.existsUnique_path u v).unique hp hq
  exact e ▸ h

theorem tree_metric_path_support {V : Type*} {G : SimpleGraph V} (ht : G.IsTree)
    {u v x : V} {p : G.Walk u v} (hp : p.IsPath) :
    x ∈ p.support ↔ G.dist u x + G.dist x v = G.dist u v := by
  constructor
  · intro hx
    obtain ⟨a,b,ha,hb,he⟩ := hp.mem_support_iff_exists_append.mp hx
    have h := tree_metric_path_length ht hp
    rw [he,Walk.length_append,tree_metric_path_length ht ha,tree_metric_path_length ht hb] at h
    exact h
  · intro h
    obtain ⟨a,ha⟩ := ht.connected.exists_walk_length_eq_dist u x
    obtain ⟨b,hb⟩ := ht.connected.exists_walk_length_eq_dist x v
    have hlen : (a.append b).length = G.dist u v := by rw [Walk.length_append,ha,hb,h]
    have eqp := (ht.existsUnique_path u v).unique hp ((a.append b).isPath_of_length_eq_dist hlen)
    rw [eqp,Walk.mem_support_append_iff]
    exact Or.inl a.end_mem_support

theorem tree_connected_interval {V : Type*} {G : SimpleGraph V} (ht : G.IsTree)
    {s : Set V} (hs : (G.induce s).Connected) {u v x : V} (hu : u ∈ s) (hv : v ∈ s)
    (h : G.dist u x + G.dist x v = G.dist u v) : x ∈ s := by
  obtain ⟨p,hp⟩ := hs.exists_isPath ⟨u,hu⟩ ⟨v,hv⟩
  let e := Embedding.induce (G := G) s
  have hq : (p.map e.toHom).IsPath := hp.map e.injective
  have hx := (tree_metric_path_support ht hq).mpr h
  rw [Walk.support_map,List.mem_map] at hx
  obtain ⟨z,_,rfl⟩ := hx
  exact z.prop

theorem tree_metric_hull_extensive {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) :
    s ⊆ tree_metric_hull G s := by
  intro x hx
  exact tree_metric_hull_mem.mpr ⟨x,hx,x,hx,by simp⟩

theorem tree_metric_hull_le_connected {V : Type*} [Fintype V] {G : SimpleGraph V} (ht : G.IsTree)
    {s : Finset V} {T : Set V} (hc : (G.induce T).Connected) (h : (s : Set V) ⊆ T) :
    (tree_metric_hull G s : Set V) ⊆ T := by
  intro x hx
  obtain ⟨u,hu,v,hv,hh⟩ := tree_metric_hull_mem.mp hx
  exact tree_connected_interval ht hc (h hu) (h hv) hh

theorem tree_metric_hull_connected {V : Type*} [Fintype V] {G : SimpleGraph V} (ht : G.IsTree)
    {s : Finset V} (hs : s.Nonempty) : (G.induce (tree_metric_hull G s : Set V)).Connected := by
  classical
  obtain ⟨u,hu⟩ := hs
  choose p hp using fun v : V => ht.connected.exists_isPath u v
  let T : Finset V := s.biUnion fun v => (p v).support.toFinset
  have hT : ∀ x, x ∈ T ↔ ∃ v ∈ s, x ∈ (p v).support := by intro x; simp [T]
  have hsub : s ⊆ T := fun x hx => (hT x).mpr ⟨x,hx,(p x).end_mem_support⟩
  have hconn : (G.induce (T : Set V)).Connected := by
    apply G.induce_connected_of_patches u (hsub hu)
    intro x hx
    obtain ⟨v,hv,hx⟩ := (hT x).mp hx
    refine ⟨{z | z ∈ (p v).support},fun z hz => (hT z).mpr ⟨v,hv,hz⟩,
      (p v).start_mem_support,hx,?_⟩
    exact (p v).connected_induce_support _ _
  have he : tree_metric_hull G s = T := by
    apply Finset.Subset.antisymm (tree_metric_hull_le_connected ht hconn hsub)
    intro x hx
    obtain ⟨v,hv,hx⟩ := (hT x).mp hx
    exact tree_metric_hull_mem.mpr ⟨u,hu,v,hv,(tree_metric_path_support ht (hp v)).mp hx⟩
  rwa [he]

theorem tree_metric_hull_terminal_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ht : G.IsTree) (s : Finset V) {x : V} (hx : G.degree x = 1) :
    x ∈ tree_metric_hull G s ↔ x ∈ s := by
  classical
  refine ⟨fun hm => ?_,fun h => tree_metric_hull_extensive _ _ h⟩
  by_contra h
  have hconn := ht.connected.induce_compl_singleton_of_degree_eq_one hx
  have hsub : (s : Set V) ⊆ {x}ᶜ := by simpa using h
  exact (tree_metric_hull_le_connected ht hconn hsub hm) rfl

open Finset SimpleGraph in
theorem fixed_core_leaf_span_metric_hull {v m : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (a : Fin m → Fin v) (p : Equiv.Perm (Fin m)) (j : ℕ) (hj : 2 ≤ j) (hm : j ≤ m) :
    fixed_core_leaf_span G a p j = j +
      ((tree_metric_hull G ((univ.filter fun i : Fin m => i.val < j).image fun i => a (p i))).card - 1) := by
  classical
  let s := (univ.filter fun i : Fin m => i.val < j).image fun i => a (p i)
  let H := tree_metric_hull G s
  have hs : s.Nonempty := ⟨a (p ⟨0,by omega⟩),mem_image.mpr ⟨⟨0,by omega⟩,by simp; omega,rfl⟩⟩
  have hsub (S : Finset (Fin v)) : (∀ i : Fin m, i.val < j → a (p i) ∈ S) ↔ s ⊆ S := by
    simp [s,Finset.subset_iff]
  unfold fixed_core_leaf_span
  rw [if_pos ⟨hj,hm⟩]
  congr 2
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨H,rfl,tree_metric_hull_connected ht hs,(hsub H).mpr (tree_metric_hull_extensive G s)⟩
  · apply le_csInf
    · exact ⟨H.card,H,rfl,tree_metric_hull_connected ht hs,(hsub H).mpr (tree_metric_hull_extensive G s)⟩
    rintro b ⟨S,rfl,hc,ha⟩
    exact card_le_card (tree_metric_hull_le_connected ht hc ((hsub S).mp ha))
