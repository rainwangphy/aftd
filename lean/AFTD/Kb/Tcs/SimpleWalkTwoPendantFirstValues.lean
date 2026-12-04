import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkPendantArmToRoot
import AFTD.Kb.Tcs.SimpleWalkPendantArmToCoreAdditive
import AFTD.Kb.Tcs.SimpleWalkMeanHitIso
import AFTD.Kb.Tcs.TreeAttachPendantPathsSwapIso
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_two_pendant_first_values

Topic: graphs   Node: a0b148d04c66

Provenance: helper lemma. Core hitting-time invariance for the pendant-arm splice toward OP-2435, arXiv:2611.34295.

For two positive pendant arms attached to one root of a connected finite graph and any core target, the hitting time from the first vertex of an s-edge arm equals the root-to-target hitting time plus 2s−1.
-/

open Finset Matrix

private lemma hs_first_arm_to_core {V : Type*} [Fintype V] (q : ℕ)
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

theorem simple_walk_two_pendant_first_values {V : Type*} [Fintype V] (a b : ℕ)
    (G : SimpleGraph V) (r v : V) (ha : 0 < a) (hb : 0 < b) (hc : G.Connected) :
    let S := tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r)
    let H := simple_walk_mean_hit S
    let R := (Sum.inr (Sum.inr r) : Fin a ⊕ (Fin b ⊕ V))
    let T := (Sum.inr (Sum.inr v) : Fin a ⊕ (Fin b ⊕ V))
    H (.inl (⟨0,ha⟩ : Fin a)) T = H R T + (2*(a : ℚ)-1) ∧
    H (.inr (.inl (⟨0,hb⟩ : Fin b))) T = H R T + (2*(b : ℚ)-1) := by
  classical
  let B := tree_attach_pendant_path b G r
  let A := tree_attach_pendant_path a G r
  let S := tree_attach_pendant_path a B (.inr r)
  let S' := tree_attach_pendant_path b A (.inr r)
  let E := tree_attach_pendant_paths_swap_iso a b G r
  let H := simple_walk_mean_hit S
  let H' := simple_walk_mean_hit S'
  let R : Fin a ⊕ (Fin b ⊕ V) := .inr (.inr r)
  let T : Fin a ⊕ (Fin b ⊕ V) := .inr (.inr v)
  let R' : Fin b ⊕ (Fin a ⊕ V) := .inr (.inr r)
  let T' : Fin b ⊕ (Fin a ⊕ V) := .inr (.inr v)
  have hB : B.Connected := (tree_attach_pendant_path_geometry b G hc r).1
  have hA : A.Connected := (tree_attach_pendant_path_geometry a G hc r).1
  have hfirst := hs_first_arm_to_core a B (.inr r) (.inr v) ha hB
  have hsecond := hs_first_arm_to_core b A (.inr r) (.inr v) hb hA
  have he1 := simple_walk_mean_hit_iso S S' E (.inr (.inl (⟨0,hb⟩ : Fin b))) T
  have he2 := simple_walk_mean_hit_iso S S' E R T
  change H (.inr (.inl (⟨0,hb⟩ : Fin b))) T = H' (.inl (⟨0,hb⟩ : Fin b)) T' at he1
  change H R T = H' R' T' at he2
  change H (.inl (⟨0,ha⟩ : Fin a)) T = H R T + (2*(a : ℚ)-1) at hfirst
  change H' (.inl (⟨0,hb⟩ : Fin b)) T' = H' R' T' + (2*(b : ℚ)-1) at hsecond
  change H (.inl (⟨0,ha⟩ : Fin a)) T = H R T + (2*(a : ℚ)-1) ∧
    H (.inr (.inl (⟨0,hb⟩ : Fin b))) T = H R T + (2*(b : ℚ)-1)
  constructor
  · exact hfirst
  · linarith
