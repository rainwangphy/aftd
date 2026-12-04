import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.SimpleWalkPendantArmToRoot
import AFTD.Kb.Tcs.SimpleWalkPendantArmToCoreAdditive
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# simple_walk_pendant_core_laplacian

Topic: graphs   Node: ec686f12e2e5

Provenance: helper lemma. Directed hitting-time analysis for OP-2435, arXiv:2611.34295.

On a connected core with one length-q pendant arm, restricting a core-target hitting function to the core adds precisely 2q at the attachment vertex to the off-target graph Laplacian.
-/

open Finset

private lemma pendant_load_core_neighbor_set {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (v : V) (hv : v ≠ r) :
    (tree_attach_pendant_path q G r).neighborFinset (.inr v) =
      (G.neighborFinset v).image Sum.inr := by
  ext z
  rw [SimpleGraph.mem_neighborFinset]
  rcases z with i | w
  · simp [tree_attach_pendant_path, hv]
  · simp [tree_attach_pendant_path, SimpleGraph.mem_neighborFinset]
private lemma pendant_load_core_degree {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (v : V) (hv : v ≠ r) :
    (tree_attach_pendant_path q G r).degree (.inr v) = G.degree v := by
  rw [SimpleGraph.degree, pendant_load_core_neighbor_set q G r v hv, Finset.card_image_of_injective _ Sum.inr_injective]
  rfl
private lemma pendant_load_root_neighbor_set {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (hq : 0 < q) :
    (tree_attach_pendant_path q G r).neighborFinset (.inr r) =
      (G.neighborFinset r).image Sum.inr ∪ {.inl (⟨0,hq⟩ : Fin q)} := by
  ext z
  rw [SimpleGraph.mem_neighborFinset]
  rcases z with i | v
  · simp [tree_attach_pendant_path, Fin.ext_iff]
  · simp [tree_attach_pendant_path, SimpleGraph.mem_neighborFinset]

private lemma pendant_load_root_neighbor_disjoint {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (hq : 0 < q) :
    Disjoint ((G.neighborFinset r).image (Sum.inr : V → Fin q ⊕ V)) {.inl (⟨0,hq⟩ : Fin q)} := by
  simp [Finset.disjoint_left]

private lemma pendant_load_root_degree {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (hq : 0 < q) :
    (tree_attach_pendant_path q G r).degree (.inr r) = G.degree r + 1 := by
  rw [SimpleGraph.degree, pendant_load_root_neighbor_set q G r hq,
    Finset.card_union_of_disjoint (pendant_load_root_neighbor_disjoint q G r hq)]
  rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_singleton]
  rfl

private lemma pendant_load_root_neighbor_sum {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (hq : 0 < q)
    (f : Fin q ⊕ V → ℚ) :
    (∑ y ∈ (tree_attach_pendant_path q G r).neighborFinset (.inr r), f y) =
      (∑ x ∈ G.neighborFinset r, f (.inr x)) + f (.inl (⟨0,hq⟩ : Fin q)) := by
  rw [pendant_load_root_neighbor_set q G r hq, Finset.sum_union (pendant_load_root_neighbor_disjoint q G r hq),
    Finset.sum_image]
  · simp
  · intro x hx y hy hxy
    exact Sum.inr.inj hxy

private lemma pendant_load_first_arm_to_core {V : Type*} [Fintype V] (q : ℕ)
    (G : SimpleGraph V) (r v : V) (hq : 0 < q) (hc : G.Connected) :
    let H := simple_walk_mean_hit (tree_attach_pendant_path q G r)
    H (.inl (⟨0,hq⟩ : Fin q)) (.inr v) = H (.inr r) (.inr v) + (2*(q : ℚ)-1) := by
  have ha := simple_walk_pendant_arm_to_root q G r (⟨0,hq⟩ : Fin q) hc
  have hb := simple_walk_pendant_arm_to_core_additive q G r v (⟨0,hq⟩ : Fin q) hc
  have hq1 : 1 ≤ 2*q := by omega
  simp only [Fin.val_mk, zero_add, Nat.cast_one, one_mul] at ha
  rw [Nat.cast_sub hq1] at ha
  push_cast at ha
  dsimp only at hb ⊢
  linarith

theorem simple_walk_pendant_core_laplacian {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (r v x : V)
    (hq : 0 < q) (hc : G.Connected) (hxv : x ≠ v) :
    let H := simple_walk_mean_hit (tree_attach_pendant_path q G r)
    (G.degree x : ℚ)*H (.inr x) (.inr v) -
      ∑ y ∈ G.neighborFinset x, H (.inr y) (.inr v) =
      (G.degree x : ℚ) + if x=r then 2*(q : ℚ) else 0 := by
  classical
  let A := tree_attach_pendant_path q G r
  let H := simple_walk_mean_hit A
  let T : Fin q ⊕ V := .inr v
  have hA := (tree_attach_pendant_path_geometry q G hc r).1
  have h := (simple_walk_mean_hit_dirichlet_rec A T hA).2 (.inr x) (by simpa [T] using hxv)
  change (A.degree (.inr x) : ℚ)*H (.inr x) T -
    (∑ y ∈ A.neighborFinset (.inr x), H y T) = (A.degree (.inr x) : ℚ) at h
  by_cases hr : x=r
  · subst x
    have hFirst := pendant_load_first_arm_to_core q G r v hq hc
    change H (.inl (⟨0,hq⟩ : Fin q)) T = H (.inr r) T+(2*(q : ℚ)-1) at hFirst
    rw [pendant_load_root_degree q G r hq, pendant_load_root_neighbor_sum q G r hq (fun y => H y T), hFirst] at h
    change (G.degree r : ℚ)*H (.inr r) T - (∑ y ∈ G.neighborFinset r, H (.inr y) T) =
      (G.degree r : ℚ) + (if r=r then 2*(q : ℚ) else 0)
    rw [if_pos rfl]
    push_cast at h
    linear_combination h
  · rw [pendant_load_core_degree q G r x hr, pendant_load_core_neighbor_set q G r x hr,
      Finset.sum_image (by intro _ _ _ _ h'; exact Sum.inr.inj h')] at h
    simpa only [if_neg hr,add_zero] using h
