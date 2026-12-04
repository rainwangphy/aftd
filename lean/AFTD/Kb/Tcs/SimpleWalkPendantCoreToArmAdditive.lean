import AFTD.Prelude
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.SimpleWalkMeanHitEqOfLaplacian
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_pendant_core_to_arm_additive

Topic: graphs   Node: e33e4819bc27

Provenance: helper lemma. Root additivity for pendant paths toward OP-2435, arXiv:2611.34295.

The mean hitting time from a core vertex to a pendant-path vertex is the sum of the hitting times from the core vertex to the root and from the root to the path vertex.
-/

theorem simple_walk_pendant_core_to_arm_additive {V : Type*} [Fintype V] (q : ℕ)
    (G : SimpleGraph V) (r v : V) (i : Fin q) (hc : G.Connected) :
    let H := simple_walk_mean_hit (tree_attach_pendant_path q G r)
    H (.inr v) (.inl i) = H (.inr v) (.inr r) + H (.inr r) (.inl i) := by
  classical
  let A := tree_attach_pendant_path q G r
  let R : Fin q ⊕ V := .inr r
  let T : Fin q ⊕ V := .inl i
  let H := simple_walk_mean_hit A
  let c : ℚ := H R T
  let D : Fin q ⊕ V → ℚ := fun z => match z with
    | .inl j => H (.inl j) R
    | .inr w => H (.inr w) T-c
  have hA : A.Connected := (tree_attach_pendant_path_geometry q G hc r).1
  have hroot := simple_walk_mean_hit_dirichlet_rec A R hA
  have htarget := simple_walk_mean_hit_dirichlet_rec A T hA
  have ht : D R = 0 := by dsimp [D,R,c]; ring
  have hrec : ∀ z : Fin q ⊕ V, z ≠ R →
      (A.degree z : ℚ)*D z - ∑ y ∈ A.neighborFinset z, D y = (A.degree z : ℚ) := by
    intro z hz
    rcases z with j | x
    · have hnb : ∀ y ∈ A.neighborFinset (.inl j), D y = H y R := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        rcases y with k | w
        · rfl
        · change j.val=0 ∧ w=r at hy
          obtain ⟨_, rfl⟩ := hy
          change H R T-c = H R R
          have hrr : H R R = 0 := hroot.1
          rw [hrr]
          dsimp [c]
          ring
      have hsum : (∑ y ∈ A.neighborFinset (.inl j), D y) =
          ∑ y ∈ A.neighborFinset (.inl j), H y R := Finset.sum_congr rfl hnb
      have hact := hroot.2 (.inl j) (by simp [R])
      change (A.degree (.inl j) : ℚ)*H (.inl j) R - _ = _
      rw [hsum]
      exact hact
    · have hx : x ≠ r := by intro he; subst x; exact hz rfl
      have hnb : ∀ y ∈ A.neighborFinset (.inr x), D y = H y T-c := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        rcases y with j | w
        · change j.val=0 ∧ x=r at hy
          exact False.elim (hx hy.2)
        · rfl
      have hsum : (∑ y ∈ A.neighborFinset (.inr x), D y) =
          (∑ y ∈ A.neighborFinset (.inr x), H y T) - (A.degree (.inr x) : ℚ)*c := by
        calc
          _ = ∑ y ∈ A.neighborFinset (.inr x), (H y T-c) := Finset.sum_congr rfl hnb
          _ = _ := by
            simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
              SimpleGraph.card_neighborFinset_eq_degree]
      have hact := htarget.2 (.inr x) (by simp [T])
      change (A.degree (.inr x) : ℚ)*(H (.inr x) T-c) - _ = _
      rw [hsum]
      linarith
  have h := simple_walk_mean_hit_eq_of_laplacian A R D hA ht hrec (.inr v)
  change H (.inr v) R = H (.inr v) T-c at h
  change H (.inr v) T = H (.inr v) R + c
  linarith
