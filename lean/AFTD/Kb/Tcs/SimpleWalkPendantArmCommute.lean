import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkMeanHitEqOfLaplacian
import AFTD.Kb.Tcs.SimpleWalkBridgeCommuteTime
import AFTD.Kb.Tcs.SimpleWalkPendantIntermediateAdditive
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.TreeAttachPendantPathEdgeCountPositive

/-!
# simple_walk_pendant_arm_commute

Topic: graphs   Node: ba207c5e6625

Provenance: helper lemma. Rooted pendant-path hitting-time reductions toward OP-2435, arXiv:2611.34295.

The sum of the two directed mean hitting times between the root and depth i+1 in a q-edge pendant path equals 2m(i+1), where m is the number of edges after attachment.
-/

open Finset Matrix

private def commutefix_hsParent {V : Type*} {q : ℕ} (r : V) (i : Fin q) : Fin q ⊕ V :=
  if hi : i.val = 0 then .inr r else .inl ⟨i.val-1, by omega⟩


private noncomputable def commutefix_hsTail {V : Type*} [Fintype V] {q : ℕ} (i : Fin q) : Finset (Fin q ⊕ V) := by
  classical
  exact Finset.univ.filter (fun z => match z with
    | .inl j => i.val ≤ j.val
    | .inr _ => False)

private lemma commutefix_hs_arm_tail_cut {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) (r : V) (i : Fin q) :
    let A := tree_attach_pendant_path q G r
    let S : Finset (Fin q ⊕ V) := commutefix_hsTail i
    .inl i ∈ S ∧ commutefix_hsParent r i ∉ S ∧ A.Adj (.inl i) (commutefix_hsParent r i) ∧
      ∀ x ∈ S, ∀ y ∉ S, A.Adj x y → x = .inl i ∧ y = commutefix_hsParent r i := by
  classical
  dsimp only
  have hiS : (Sum.inl i : Fin q ⊕ V) ∈ commutefix_hsTail i := by simp [commutefix_hsTail]
  have hparent : commutefix_hsParent r i ∉ (commutefix_hsTail i : Finset (Fin q ⊕ V)) := by
    by_cases hi : i.val = 0
    · simp [commutefix_hsParent,hi,commutefix_hsTail]
    · simp [commutefix_hsParent,hi,commutefix_hsTail]
      change i.val-1 < i.val
      omega
  have hadj : (tree_attach_pendant_path q G r).Adj (.inl i) (commutefix_hsParent r i) := by
    by_cases hi : i.val = 0
    · simp [commutefix_hsParent,hi,tree_attach_pendant_path]
    · simp [commutefix_hsParent,hi,tree_attach_pendant_path]
      omega
  refine ⟨hiS,hparent,hadj,?_⟩
  intro x hx y hy hxy
  rcases x with k | x
  · have hik : i.val ≤ k.val := by simpa [commutefix_hsTail] using hx
    rcases y with l | y
    · have hli : l.val < i.val := by simpa [commutefix_hsTail] using hy
      change k.val+1=l.val ∨ l.val+1=k.val at hxy
      have hki : k = i := Fin.ext (by omega)
      have hi : i.val ≠ 0 := by omega
      constructor
      · exact congrArg Sum.inl hki
      · simp [commutefix_hsParent,hi,Fin.ext_iff]
        omega
    · change k.val=0 ∧ y=r at hxy
      have hi : i.val = 0 := by omega
      have hki : k = i := Fin.ext (by omega)
      constructor
      · exact congrArg Sum.inl hki
      · simp [commutefix_hsParent,hi,hxy.2]
  · have : (Sum.inr x : Fin q ⊕ V) ∉ commutefix_hsTail i := by simp [commutefix_hsTail]
    exact False.elim (this hx)

private lemma commutefix_hs_arm_parent_commute {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ)
    (G : SimpleGraph V) (r : V) [DecidableRel (tree_attach_pendant_path q G r).Adj]
    (i : Fin q) (hc : G.Connected) :
    let A := tree_attach_pendant_path q G r
    let H := simple_walk_mean_hit A
    H (.inl i) (commutefix_hsParent r i) + H (commutefix_hsParent r i) (.inl i) = 2*(A.edgeFinset.card : ℚ) := by
  classical
  let A := tree_attach_pendant_path q G r
  have hA : A.Connected := (tree_attach_pendant_path_geometry q G hc r).1
  have hcut := commutefix_hs_arm_tail_cut q G r i
  dsimp only at hcut
  exact simple_walk_bridge_commute_time A (commutefix_hsTail i) (.inl i) (commutefix_hsParent r i) hA hcut.1 hcut.2.1 hcut.2.2.1 hcut.2.2.2

theorem simple_walk_pendant_arm_commute
    {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (i : Fin q) (hc : G.Connected) :
    simple_walk_mean_hit (tree_attach_pendant_path q G r) (.inl i) (.inr r) +
      simple_walk_mean_hit (tree_attach_pendant_path q G r) (.inr r) (.inl i) =
      2*((G.edgeFinset.card+q : ℕ) : ℚ)*((i.val+1 : ℕ) : ℚ) := by
  classical
  let A := tree_attach_pendant_path q G r
  let H := simple_walk_mean_hit A
  let m : ℚ := (A.edgeFinset.card : ℚ)
  have hq : 0 < q := by have := i.isLt; omega
  have he : A.edgeFinset.card = G.edgeFinset.card+q := tree_attach_pendant_path_edge_count_positive q G r hq
  have hall : ∀ k : ℕ, ∀ hk : k < q,
      H (.inl (⟨k,hk⟩ : Fin q)) (.inr r) + H (.inr r) (.inl (⟨k,hk⟩ : Fin q)) =
        2*m*((k+1 : ℕ) : ℚ) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h := commutefix_hs_arm_parent_commute q G r (⟨0,hk⟩ : Fin q) hc
      simp only [commutefix_hsParent,Fin.val_mk,if_pos rfl] at h
      change H (.inl (⟨0,hk⟩ : Fin q)) (.inr r) + H (.inr r) (.inl (⟨0,hk⟩ : Fin q)) = 2*m at h
      simpa [m] using h
    | succ k ih =>
      intro hk
      have hk' : k < q := by omega
      let i0 : Fin q := ⟨k,hk'⟩
      let i1 : Fin q := ⟨k+1,hk⟩
      have hparent : commutefix_hsParent r i1 = .inl i0 := by
        simp [commutefix_hsParent,i1,i0,Fin.ext_iff]
      have hstep := commutefix_hs_arm_parent_commute q G r i1 hc
      rw [hparent] at hstep
      have hmid := simple_walk_pendant_intermediate_additive q G r i0 i1 hc (by dsimp [i0,i1]; omega)
      dsimp only at hmid
      have hind := ih hk'
      change H (.inl i1) (.inr r) + H (.inr r) (.inl i1) = 2*m*(((k+1)+1 : ℕ) : ℚ)
      change H (.inl i1) (.inl i0) + H (.inl i0) (.inl i1) = 2*m at hstep
      change H (.inr r) (.inl i1) = H (.inr r) (.inl i0) + H (.inl i0) (.inl i1) ∧
        H (.inl i1) (.inr r) = H (.inl i1) (.inl i0) + H (.inl i0) (.inr r) at hmid
      change H (.inl i0) (.inr r) + H (.inr r) (.inl i0) = 2*m*((k+1 : ℕ) : ℚ) at hind
      push_cast at *
      nlinarith [hmid.1,hmid.2,hstep,hind]
  have h := hall i.val i.isLt
  change H (.inl i) (.inr r) + H (.inr r) (.inl i) = 2*m*((i.val+1 : ℕ) : ℚ) at h
  change H (.inl i) (.inr r) + H (.inr r) (.inl i) =
    2*((G.edgeFinset.card+q : ℕ) : ℚ)*((i.val+1 : ℕ) : ℚ)
  dsimp [m] at h
  simpa [he] using h
