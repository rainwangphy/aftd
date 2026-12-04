import AFTD.Prelude
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# pendant_core_laplacian_projection

Topic: graphs   Node: 31537a66062c

Provenance: helper lemma. Directed hitting-time analysis for OP-2435, arXiv:2611.34295.

Restricting a function to the old core preserves its existing Laplacian load and adds 2q at the root when the first arm value exceeds its root value by 2q−1.
-/

open Finset

private lemma pendantProject_core_neighbor_set {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (v : V) (hv : v ≠ r) :
    (tree_attach_pendant_path q G r).neighborFinset (.inr v) =
      (G.neighborFinset v).image Sum.inr := by
  ext z
  rw [SimpleGraph.mem_neighborFinset]
  rcases z with i | w
  · simp [tree_attach_pendant_path, hv]
  · simp [tree_attach_pendant_path, SimpleGraph.mem_neighborFinset]
private lemma pendantProject_core_degree {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (v : V) (hv : v ≠ r) :
    (tree_attach_pendant_path q G r).degree (.inr v) = G.degree v := by
  rw [SimpleGraph.degree, pendantProject_core_neighbor_set q G r v hv, Finset.card_image_of_injective _ Sum.inr_injective]
  rfl
private lemma pendantProject_root_neighbor_set {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (hq : 0 < q) :
    (tree_attach_pendant_path q G r).neighborFinset (.inr r) =
      (G.neighborFinset r).image Sum.inr ∪ {.inl (⟨0,hq⟩ : Fin q)} := by
  ext z
  rw [SimpleGraph.mem_neighborFinset]
  rcases z with i | v
  · simp [tree_attach_pendant_path, Fin.ext_iff]
  · simp [tree_attach_pendant_path, SimpleGraph.mem_neighborFinset]

private lemma pendantProject_root_neighbor_disjoint {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (hq : 0 < q) :
    Disjoint ((G.neighborFinset r).image (Sum.inr : V → Fin q ⊕ V)) {.inl (⟨0,hq⟩ : Fin q)} := by
  simp [Finset.disjoint_left]

private lemma pendantProject_root_degree {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (hq : 0 < q) :
    (tree_attach_pendant_path q G r).degree (.inr r) = G.degree r + 1 := by
  rw [SimpleGraph.degree, pendantProject_root_neighbor_set q G r hq,
    Finset.card_union_of_disjoint (pendantProject_root_neighbor_disjoint q G r hq)]
  rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_singleton]
  rfl

private lemma pendantProject_root_neighbor_sum {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (hq : 0 < q)
    (f : Fin q ⊕ V → ℚ) :
    (∑ y ∈ (tree_attach_pendant_path q G r).neighborFinset (.inr r), f y) =
      (∑ x ∈ G.neighborFinset r, f (.inr x)) + f (.inl (⟨0,hq⟩ : Fin q)) := by
  rw [pendantProject_root_neighbor_set q G r hq, Finset.sum_union (pendantProject_root_neighbor_disjoint q G r hq),
    Finset.sum_image]
  · simp
  · intro x hx y hy hxy
    exact Sum.inr.inj hxy

theorem pendant_core_laplacian_projection {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj]
    (hq : 0 < q) (f : Fin q ⊕ V → ℚ) (g : V → ℚ) (v : V)
    (hfirst : f (.inl (⟨0,hq⟩ : Fin q)) = f (.inr r) + (2*(q : ℚ)-1))
    (hrec : ∀ x : V, x ≠ v →
      ((tree_attach_pendant_path q G r).degree (.inr x) : ℚ)*f (.inr x) -
        ∑ y ∈ (tree_attach_pendant_path q G r).neighborFinset (.inr x), f y =
          ((tree_attach_pendant_path q G r).degree (.inr x) : ℚ)+g x) (x : V) (hxv : x ≠ v) :
    (G.degree x : ℚ)*f (.inr x) - ∑ y ∈ G.neighborFinset x, f (.inr y) =
      (G.degree x : ℚ) + g x + (if x=r then 2*(q : ℚ) else 0) := by
  have h := hrec x hxv
  by_cases hr : x=r
  · subst x
    rw [pendantProject_root_degree q G r hq, pendantProject_root_neighbor_sum q G r hq f, hfirst] at h
    rw [if_pos rfl]
    push_cast at h
    linear_combination h
  · rw [pendantProject_core_degree q G r x hr, pendantProject_core_neighbor_set q G r x hr,
      Finset.sum_image (by intro _ _ _ _ h'; exact Sum.inr.inj h')] at h
    rw [if_neg hr,add_zero]
    exact h
