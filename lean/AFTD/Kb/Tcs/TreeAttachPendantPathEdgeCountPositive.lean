import AFTD.Prelude
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# tree_attach_pendant_path_edge_count_positive

Topic: graphs   Node: 739e8a9e5f6c

Provenance: helper lemma. Pendant-path edge count for the hitting-time splice toward OP-2435, arXiv:2611.34295.

Attaching a positive-length q-edge pendant path to a finite simple graph adds exactly q edges.
-/

open Finset

private def edgefix_hsParent {V : Type*} {q : ℕ} (r : V) (i : Fin q) : Fin q ⊕ V :=
  if hi : i.val = 0 then .inr r else .inl ⟨i.val-1, by omega⟩

private def edgefix_hsChild {V : Type*} {q : ℕ} (i : Fin q) : Finset (Fin q ⊕ V) := by
  classical
  exact if hi : i.val+1 < q then {.inl ⟨i.val+1, hi⟩} else ∅

private lemma edgefix_hs_arm_neighbor_set {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) (r : V) [DecidableRel (tree_attach_pendant_path q G r).Adj] (i : Fin q) :
    (tree_attach_pendant_path q G r).neighborFinset (.inl i) = {edgefix_hsParent r i} ∪ edgefix_hsChild i := by
  ext z
  rw [SimpleGraph.mem_neighborFinset]
  rcases z with j | v
  · by_cases hi : i.val = 0 <;> by_cases hj : i.val+1 < q <;>
      simp_all [tree_attach_pendant_path, edgefix_hsParent, edgefix_hsChild, Fin.ext_iff] <;>
      (first | split_ifs | skip) <;> (try simp_all [Fin.ext_iff]) <;> omega
  · by_cases hi : i.val = 0 <;> by_cases hj : i.val+1 < q <;>
      simp_all [tree_attach_pendant_path, edgefix_hsParent, edgefix_hsChild, Fin.ext_iff] <;>
      split_ifs <;> simp_all

private lemma edgefix_hs_core_neighbor_set {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (v : V) (hv : v ≠ r) :
    (tree_attach_pendant_path q G r).neighborFinset (.inr v) =
      (G.neighborFinset v).image Sum.inr := by
  ext z
  rw [SimpleGraph.mem_neighborFinset]
  rcases z with i | w
  · simp [tree_attach_pendant_path, hv]
  · simp [tree_attach_pendant_path, SimpleGraph.mem_neighborFinset]

private lemma edgefix_hs_parent_not_child {V : Type*} [DecidableEq V] {q : ℕ} (r : V) (i : Fin q) :
    edgefix_hsParent r i ∉ edgefix_hsChild i := by
  by_cases hi : i.val = 0 <;> by_cases hj : i.val+1 < q <;>
    simp_all [edgefix_hsParent, edgefix_hsChild, Fin.ext_iff] <;>
    (first | split_ifs | skip) <;> (try simp_all [Fin.ext_iff]) <;> omega

private lemma edgefix_hs_arm_neighbor_sum {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) (r : V) [DecidableRel (tree_attach_pendant_path q G r).Adj]
    (i : Fin q) (f : Fin q ⊕ V → ℚ) :
    (∑ y ∈ (tree_attach_pendant_path q G r).neighborFinset (.inl i), f y) =
      f (edgefix_hsParent r i) + ∑ y ∈ edgefix_hsChild i, f y := by
  rw [edgefix_hs_arm_neighbor_set, Finset.singleton_union, Finset.sum_insert (edgefix_hs_parent_not_child r i)]

private lemma edgefix_hs_arm_degree {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) (r : V) [DecidableRel (tree_attach_pendant_path q G r).Adj]
    (i : Fin q) :
    (tree_attach_pendant_path q G r).degree (.inl i) =
      1 + if i.val+1 < q then 1 else 0 := by
  rw [SimpleGraph.degree, edgefix_hs_arm_neighbor_set, Finset.singleton_union,
    Finset.card_insert_of_notMem (edgefix_hs_parent_not_child r i)]
  by_cases h : i.val+1 < q <;> simp [edgefix_hsChild, h]

private lemma edgefix_hs_core_degree {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (v : V) (hv : v ≠ r) :
    (tree_attach_pendant_path q G r).degree (.inr v) = G.degree v := by
  rw [SimpleGraph.degree, edgefix_hs_core_neighbor_set q G r v hv, Finset.card_image_of_injective _ Sum.inr_injective]
  rfl

private lemma edgefix_hs_root_neighbor_set {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (hq : 0 < q) :
    (tree_attach_pendant_path q G r).neighborFinset (.inr r) =
      (G.neighborFinset r).image Sum.inr ∪ {.inl (⟨0,hq⟩ : Fin q)} := by
  ext z
  rw [SimpleGraph.mem_neighborFinset]
  rcases z with i | v
  · simp [tree_attach_pendant_path, Fin.ext_iff]
  · simp [tree_attach_pendant_path, SimpleGraph.mem_neighborFinset]

private lemma edgefix_hs_root_neighbor_disjoint {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (hq : 0 < q) :
    Disjoint ((G.neighborFinset r).image (Sum.inr : V → Fin q ⊕ V)) {.inl (⟨0,hq⟩ : Fin q)} := by
  simp [Finset.disjoint_left]

private lemma edgefix_hs_root_degree {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (hq : 0 < q) :
    (tree_attach_pendant_path q G r).degree (.inr r) = G.degree r + 1 := by
  rw [SimpleGraph.degree, edgefix_hs_root_neighbor_set q G r hq,
    Finset.card_union_of_disjoint (edgefix_hs_root_neighbor_disjoint q G r hq)]
  rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_singleton]
  rfl

private lemma edgefix_hs_root_neighbor_sum {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (hq : 0 < q)
    (f : Fin q ⊕ V → ℚ) :
    (∑ y ∈ (tree_attach_pendant_path q G r).neighborFinset (.inr r), f y) =
      (∑ x ∈ G.neighborFinset r, f (.inr x)) + f (.inl (⟨0,hq⟩ : Fin q)) := by
  rw [edgefix_hs_root_neighbor_set q G r hq, Finset.sum_union (edgefix_hs_root_neighbor_disjoint q G r hq),
    Finset.sum_image]
  · simp
  · intro x hx y hy hxy
    exact Sum.inr.inj hxy

private lemma edgefix_hs_arm_degree_sum {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) (r : V) [DecidableRel (tree_attach_pendant_path q G r).Adj]
    (hq : 0 < q) :
    (∑ i : Fin q, (tree_attach_pendant_path q G r).degree (.inl i)) = 2*q-1 := by
  cases q with
  | zero => omega
  | succ n =>
    simp_rw [edgefix_hs_arm_degree]
    rw [Fin.sum_univ_castSucc]
    have hall : ∀ i : Fin n, i.val+1 < n+1 := by intro i; have := i.isLt; omega
    simp [hall]
    omega

private lemma edgefix_hs_attached_core_degree_sum {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (hq : 0 < q) :
    (∑ x : V, (tree_attach_pendant_path q G r).degree (.inr x)) =
      (∑ x : V, G.degree x)+1 := by
  have hd (x : V) : (tree_attach_pendant_path q G r).degree (.inr x) =
      G.degree x + if x = r then 1 else 0 := by
    by_cases hx : x = r
    · subst x
      simp [edgefix_hs_root_degree q G r hq]
    · simp [hx, edgefix_hs_core_degree q G r x hx]
  simp_rw [hd]
  simp [Finset.sum_add_distrib]

theorem tree_attach_pendant_path_edge_count_positive {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (hq : 0 < q) :
    (tree_attach_pendant_path q G r).edgeFinset.card = G.edgeFinset.card+q := by
  let A := tree_attach_pendant_path q G r
  have hsum : (∑ z : Fin q ⊕ V, A.degree z) = (∑ x : V, G.degree x)+2*q := by
    rw [Fintype.sum_sum_type]
    rw [edgefix_hs_arm_degree_sum q G r hq, edgefix_hs_attached_core_degree_sum q G r hq]
    omega
  have hA := A.sum_degrees_eq_twice_card_edges
  have hG := G.sum_degrees_eq_twice_card_edges
  rw [hsum,hG] at hA
  change A.edgeFinset.card = G.edgeFinset.card+q
  omega
