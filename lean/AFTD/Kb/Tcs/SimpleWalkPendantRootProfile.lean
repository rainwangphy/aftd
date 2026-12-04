import AFTD.Prelude
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.SimpleWalkMeanHitEqOfLaplacian
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_pendant_root_profile

Topic: graphs   Node: 270a8fa13326

Provenance: helper lemma. Rooted pendant-path hitting-time profile for OP-2435, arXiv:2611.34295.

Attach a q-edge pendant path to the root of a connected finite graph. The mean hitting time of the root from path depth i is i(2q−i); from an original vertex it equals the original mean hitting time of the root.
-/

open Finset

private def hsParent {V : Type*} {q : ℕ} (r : V) (i : Fin q) : Fin q ⊕ V :=
  if hi : i.val = 0 then .inr r else .inl ⟨i.val-1, by omega⟩

private def hsChild {V : Type*} {q : ℕ} (i : Fin q) : Finset (Fin q ⊕ V) := by
  classical
  exact if hi : i.val+1 < q then {.inl ⟨i.val+1, hi⟩} else ∅

private lemma hs_arm_neighbor_set {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) (r : V) [DecidableRel (tree_attach_pendant_path q G r).Adj] (i : Fin q) :
    (tree_attach_pendant_path q G r).neighborFinset (.inl i) = {hsParent r i} ∪ hsChild i := by
  ext z
  rw [SimpleGraph.mem_neighborFinset]
  rcases z with j | v
  · by_cases hi : i.val = 0 <;> by_cases hj : i.val+1 < q <;>
      simp_all [tree_attach_pendant_path, hsParent, hsChild, Fin.ext_iff] <;>
      (first | split_ifs | skip) <;> (try simp_all [Fin.ext_iff]) <;> omega
  · by_cases hi : i.val = 0 <;> by_cases hj : i.val+1 < q <;>
      simp_all [tree_attach_pendant_path, hsParent, hsChild, Fin.ext_iff] <;>
      split_ifs <;> simp_all

private lemma hs_core_neighbor_set {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (v : V) (hv : v ≠ r) :
    (tree_attach_pendant_path q G r).neighborFinset (.inr v) =
      (G.neighborFinset v).image Sum.inr := by
  ext z
  rw [SimpleGraph.mem_neighborFinset]
  rcases z with i | w
  · simp [tree_attach_pendant_path, hv]
  · simp [tree_attach_pendant_path, SimpleGraph.mem_neighborFinset]

private lemma hs_parent_not_child {V : Type*} [DecidableEq V] {q : ℕ} (r : V) (i : Fin q) :
    hsParent r i ∉ hsChild i := by
  by_cases hi : i.val = 0 <;> by_cases hj : i.val+1 < q <;>
    simp_all [hsParent, hsChild, Fin.ext_iff] <;>
    (first | split_ifs | skip) <;> (try simp_all [Fin.ext_iff]) <;> omega

private lemma hs_arm_neighbor_sum {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) (r : V) [DecidableRel (tree_attach_pendant_path q G r).Adj]
    (i : Fin q) (f : Fin q ⊕ V → ℚ) :
    (∑ y ∈ (tree_attach_pendant_path q G r).neighborFinset (.inl i), f y) =
      f (hsParent r i) + ∑ y ∈ hsChild i, f y := by
  rw [hs_arm_neighbor_set, Finset.singleton_union, Finset.sum_insert (hs_parent_not_child r i)]

private lemma hs_arm_degree {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) (r : V) [DecidableRel (tree_attach_pendant_path q G r).Adj]
    (i : Fin q) :
    (tree_attach_pendant_path q G r).degree (.inl i) =
      1 + if i.val+1 < q then 1 else 0 := by
  rw [SimpleGraph.degree, hs_arm_neighbor_set, Finset.singleton_union,
    Finset.card_insert_of_notMem (hs_parent_not_child r i)]
  by_cases h : i.val+1 < q <;> simp [hsChild, h]

private lemma hs_core_degree {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj] (v : V) (hv : v ≠ r) :
    (tree_attach_pendant_path q G r).degree (.inr v) = G.degree v := by
  rw [SimpleGraph.degree, hs_core_neighbor_set q G r v hv, Finset.card_image_of_injective _ Sum.inr_injective]
  rfl

private noncomputable def hsArmProfile {V : Type*} [Fintype V]
    (q : ℕ) (G : SimpleGraph V) (r : V) : Fin q ⊕ V → ℚ
  | .inl i => ((i.val : ℚ)+1)*(2*(q : ℚ)-((i.val : ℚ)+1))
  | .inr v => simple_walk_mean_hit G v r

private lemma hs_quad_internal (q h : ℚ) :
    2*(h*(2*q-h)) - ((h-1)*(2*q-(h-1))) - ((h+1)*(2*q-(h+1))) = 2 := by ring

private lemma hs_quad_leaf (q : ℚ) :
    q*(2*q-q) - (q-1)*(2*q-(q-1)) = 1 := by ring

private lemma hs_core_profile_rec {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj]
    (hc : G.Connected) (v : V) (hv : v ≠ r) :
    ((tree_attach_pendant_path q G r).degree (.inr v) : ℚ) * hsArmProfile q G r (.inr v) -
      (∑ y ∈ (tree_attach_pendant_path q G r).neighborFinset (.inr v), hsArmProfile q G r y) =
      ((tree_attach_pendant_path q G r).degree (.inr v) : ℚ) := by
  rw [hs_core_degree q G r v hv, hs_core_neighbor_set q G r v hv]
  rw [Finset.sum_image]
  · simpa only [hsArmProfile] using (simple_walk_mean_hit_dirichlet_rec G r hc).2 v hv
  · intro x hx y hy hxy
    exact Sum.inr.inj hxy

private lemma hs_arm_profile_rec {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    [DecidableRel (tree_attach_pendant_path q G r).Adj]
    (hc : G.Connected) (i : Fin q) :
    ((tree_attach_pendant_path q G r).degree (.inl i) : ℚ) * hsArmProfile q G r (.inl i) -
      (∑ y ∈ (tree_attach_pendant_path q G r).neighborFinset (.inl i), hsArmProfile q G r y) =
      ((tree_attach_pendant_path q G r).degree (.inl i) : ℚ) := by
  have hroot := (simple_walk_mean_hit_dirichlet_rec G r hc).1
  simp only [hs_arm_degree, hs_arm_neighbor_sum]
  by_cases hi : i.val = 0 <;> by_cases hj : i.val+1 < q <;>
    (try simp_all [hsArmProfile, hsParent, hsChild]) <;>
    (try split_ifs) <;> (try simp_all [hsArmProfile, hsParent, hsChild]) <;>
    (try push_cast) <;> (try ring) <;> (try omega)
  all_goals have hiLt := i.isLt
  all_goals first
    | have hq : q = 1 := by omega
      norm_num [hq]
    | have hi1 : 1 ≤ i.val := by omega
      rw [Nat.cast_sub hi1]
      push_cast
      try ring
      all_goals
        have hq : q = i.val+1 := by omega
        have hqQ : (q : ℚ) = (i.val : ℚ)+1 := by exact_mod_cast hq
        linarith

theorem simple_walk_pendant_root_profile {V : Type*} [Fintype V] (q : ℕ)
    (G : SimpleGraph V) (r : V) (hc : G.Connected) :
    ∀ z : Fin q ⊕ V,
      simple_walk_mean_hit (tree_attach_pendant_path q G r) z (.inr r) =
        match z with
        | .inl i => ((i.val : ℚ)+1)*(2*(q : ℚ)-((i.val : ℚ)+1))
        | .inr v => simple_walk_mean_hit G v r := by
  classical
  let A := tree_attach_pendant_path q G r
  have hA : A.Connected := (tree_attach_pendant_path_geometry q G hc r).1
  have ht : hsArmProfile q G r (.inr r) = 0 := by
    simpa [hsArmProfile] using (simple_walk_mean_hit_dirichlet_rec G r hc).1
  have hrec : ∀ z : Fin q ⊕ V, z ≠ .inr r →
      (A.degree z : ℚ)*hsArmProfile q G r z - ∑ y ∈ A.neighborFinset z, hsArmProfile q G r y =
        (A.degree z : ℚ) := by
    intro z hz
    rcases z with j | v
    · exact hs_arm_profile_rec q G r hc j
    · have hv : v ≠ r := by intro h; subst v; exact hz rfl
      exact hs_core_profile_rec q G r hc v hv
  exact simple_walk_mean_hit_eq_of_laplacian A (.inr r) (hsArmProfile q G r) hA ht hrec
