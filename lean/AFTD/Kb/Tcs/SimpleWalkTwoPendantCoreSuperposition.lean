import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkPendantCoreLaplacian
import AFTD.Kb.Tcs.PendantCoreLaplacianProjection
import AFTD.Kb.Tcs.TreeAttachPendantPathsSwapRootsIso
import AFTD.Kb.Tcs.SimpleWalkMeanHitIso
import AFTD.Kb.Tcs.SimpleWalkPendantRootProfile
import AFTD.Kb.Tcs.SimpleWalkPendantArmToCoreAdditive
import AFTD.Kb.Tcs.GroundedLaplacianZeroSolution
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# simple_walk_two_pendant_core_superposition

Topic: graphs   Node: 8c8b31cc0400

Provenance: helper lemma. Directed hitting-time analysis for OP-2435, arXiv:2611.34295.

With two paths attached at any two specified roots of a connected core, the increment of each directed core-to-core hitting time is the sum of the increments from attaching the paths separately.
-/

open Finset

theorem simple_walk_two_pendant_core_superposition {V : Type*} [Fintype V] [DecidableEq V]
    (a b : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (r s u v : V)
    (ha : 0 < a) (hb : 0 < b) (hc : G.Connected) :
    simple_walk_mean_hit (tree_attach_pendant_path a (tree_attach_pendant_path b G s) (.inr r))
      (.inr (.inr u)) (.inr (.inr v)) + simple_walk_mean_hit G u v =
    simple_walk_mean_hit (tree_attach_pendant_path a G r) (.inr u) (.inr v) +
      simple_walk_mean_hit (tree_attach_pendant_path b G s) (.inr u) (.inr v) := by
  classical
  let A := tree_attach_pendant_path a G r
  let B := tree_attach_pendant_path b G s
  let S := tree_attach_pendant_path a B (.inr r)
  let U := tree_attach_pendant_path b A (.inr s)
  let e : S ≃g U := tree_attach_pendant_paths_swap_roots_iso a b G r s
  let f := fun (x : Fin b ⊕ V) => simple_walk_mean_hit S (.inr x) (.inr (.inr v))
  let P := fun x : V => f (.inr x)
  let F := fun x : V => simple_walk_mean_hit A (.inr x) (.inr v)
  let J := fun x : V => simple_walk_mean_hit B (.inr x) (.inr v)
  let H := fun x : V => simple_walk_mean_hit G x v
  have hA : A.Connected := (tree_attach_pendant_path_geometry a G hc r).1
  have hB : B.Connected := (tree_attach_pendant_path_geometry b G hc s).1
  have hS : S.Connected := (tree_attach_pendant_path_geometry a B hB (.inr r)).1
  have hfirst : f (.inl (⟨0,hb⟩ : Fin b)) = f (.inr s)+(2*(b : ℚ)-1) := by
    have h1 := (simple_walk_pendant_root_profile b A (.inr s) hA (.inl (⟨0,hb⟩ : Fin b)))
    change simple_walk_mean_hit U (.inl ⟨0,hb⟩) (.inr (.inr s)) = _ at h1
    have h2 := simple_walk_pendant_arm_to_core_additive b A (.inr s) (.inr v) ⟨0,hb⟩ hA
    change simple_walk_mean_hit U (.inl ⟨0,hb⟩) (.inr (.inr v)) =
      simple_walk_mean_hit U (.inl ⟨0,hb⟩) (.inr (.inr s)) +
      simple_walk_mean_hit U (.inr (.inr s)) (.inr (.inr v)) at h2
    unfold f
    rw [simple_walk_mean_hit_iso S U e, simple_walk_mean_hit_iso S U e]
    change simple_walk_mean_hit U (.inl ⟨0,hb⟩) (.inr (.inr v)) =
      simple_walk_mean_hit U (.inr (.inr s)) (.inr (.inr v)) + _
    rw [h2,h1]; norm_num; ring
  have hrec (x : V) (hx : x ≠ v) :
      (G.degree x : ℚ)*P x - ∑ y ∈ G.neighborFinset x, P y =
        (G.degree x : ℚ) + (if x=r then 2*(a : ℚ) else 0) + (if x=s then 2*(b : ℚ) else 0) := by
    apply pendant_core_laplacian_projection b G s hb f (fun x => if x=r then 2*(a : ℚ) else 0) v hfirst _ x hx
    intro y hyv
    have h := simple_walk_pendant_core_laplacian a B (.inr r) (.inr v) (.inr y) ha hB (by simpa using hyv)
    simpa only [Sum.inr.injEq] using h
  let D := fun x => P x + H x - F x - J x
  have hD : ∀ x, D x = 0 := by
    apply grounded_laplacian_zero_solution G v D hc
    · have hp : P v = 0 := (simple_walk_mean_hit_dirichlet_rec S (.inr (.inr v)) hS).1
      have hh : H v = 0 := (simple_walk_mean_hit_dirichlet_rec G v hc).1
      have hf : F v = 0 := (simple_walk_mean_hit_dirichlet_rec A (.inr v) hA).1
      have hj : J v = 0 := (simple_walk_mean_hit_dirichlet_rec B (.inr v) hB).1
      simp only [D,hp,hh,hf,hj]; norm_num
    · intro x hx
      have hf := simple_walk_pendant_core_laplacian a G r v x ha hc hx
      have hj := simple_walk_pendant_core_laplacian b G s v x hb hc hx
      have hh := (simple_walk_mean_hit_dirichlet_rec G v hc).2 x hx
      change (G.degree x : ℚ)*F x - ∑ y ∈ G.neighborFinset x, F y = _ at hf
      change (G.degree x : ℚ)*J x - ∑ y ∈ G.neighborFinset x, J y = _ at hj
      change (G.degree x : ℚ)*H x - ∑ y ∈ G.neighborFinset x, H y = _ at hh
      simp only [D,Finset.sum_sub_distrib,Finset.sum_add_distrib]
      linear_combination hrec x hx + hh - hf - hj
  change P u + H u = F u + J u
  have h := hD u
  dsimp only [D] at h
  linarith only [h]
