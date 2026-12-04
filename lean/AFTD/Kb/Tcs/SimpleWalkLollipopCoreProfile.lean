import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkPendantCoreLaplacian
import AFTD.Kb.Tcs.GroundedLaplacianZeroSolution
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# simple_walk_lollipop_core_profile

Topic: graphs   Node: 38135dfaa676

Provenance: helper lemma. Directed hitting-time analysis for OP-2435, arXiv:2611.34295.

For a clique of order p carrying a positive length-q pendant path, a distinct core-to-core hitting time is p−1 plus 2q/p if the target differs from the attachment vertex and another 2q/p if the source is that vertex.
-/

open Finset

theorem simple_walk_lollipop_core_profile (p q : ℕ) (r u v : Fin p) (hq : 0 < q) :
    let H := simple_walk_mean_hit (tree_attach_pendant_path q (⊤ : SimpleGraph (Fin p)) r)
    H (.inr u) (.inr v) = if u = v then 0 else
      (p : ℚ)-1 + (if v=r then 0 else 2*(q : ℚ)/(p : ℚ)) +
        (if u=r then 2*(q : ℚ)/(p : ℚ) else 0) := by
  classical
  let G : SimpleGraph (Fin p) := ⊤
  let A := tree_attach_pendant_path q G r
  let H := simple_walk_mean_hit A
  let T := fun x : Fin p => H (.inr x) (.inr v)
  let C : ℚ := if v=r then 0 else 2*(q : ℚ)/(p : ℚ)
  let B : ℚ := (p : ℚ)-1+C
  let f (x : Fin p) : ℚ := (B-(if x=v then B else 0))+(if x=r then C else 0)
  have hp : 0 < p := Nat.zero_lt_of_lt r.isLt
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  letI : Nonempty (Fin p) := ⟨r⟩
  have hc : G.Connected := SimpleGraph.connected_top
  have hA := (tree_attach_pendant_path_geometry q G hc r).1
  have hneigh (x : Fin p) : G.neighborFinset x = univ.erase x := by
    ext y; simp [G,SimpleGraph.mem_neighborFinset,ne_comm]
  have hdeg (x : Fin p) : (G.degree x : ℚ) = (p : ℚ)-1 := by
    rw [SimpleGraph.degree,hneigh,Finset.card_erase_of_mem (mem_univ _),Finset.card_univ,Fintype.card_fin,
      Nat.cast_sub hp,Nat.cast_one]
  have hf0 : f v = 0 := by by_cases he : v=r <;> simp [f,C,he]
  have hsum : (∑ x : Fin p, f x) = (p : ℚ)*B-B+C := by
    simp only [f,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp
  have hf (x : Fin p) (hxv : x ≠ v) :
      (G.degree x : ℚ)*f x - ∑ y ∈ G.neighborFinset x, f y =
      (G.degree x : ℚ) + if x=r then 2*(q : ℚ) else 0 := by
    have he := Finset.sum_erase_add (univ : Finset (Fin p)) f (mem_univ x)
    rw [hsum] at he
    rw [hdeg,hneigh]
    have hfx : f x = B + (if x=r then C else 0) := by simp [f,hxv]
    rw [hfx] at he ⊢
    by_cases hr : x=r
    · have hvr : v ≠ r := fun h => hxv (hr.trans h.symm)
      have hC : (p : ℚ)*C=2*q := by dsimp only [C]; rw [if_neg hvr]; field_simp
      simp only [if_pos hr] at he ⊢
      dsimp only [B] at he ⊢
      linarith only [he,hC]
    · simp only [if_neg hr] at he ⊢
      dsimp only [B] at he ⊢
      linarith only [he]
  have hzero : ∀ x, T x - f x = 0 := by
    apply grounded_laplacian_zero_solution G v _ hc
    · have hT : T v = 0 := (simple_walk_mean_hit_dirichlet_rec A (.inr v) hA).1
      simp only [hT,hf0,sub_self]
    · intro x hx
      have hT := simple_walk_pendant_core_laplacian q G r v x hq hc hx
      change (G.degree x : ℚ)*T x - ∑ y ∈ G.neighborFinset x, T y = _ at hT
      rw [Finset.sum_sub_distrib]; linarith only [hT,hf x hx]
  change T u = _
  rw [sub_eq_zero.mp (hzero u)]
  by_cases huv : u=v
  · subst u; simpa using hf0
  · by_cases hur : u=r
    · have hvr : v ≠ r := fun h => huv (hur.trans h.symm)
      simp [f,B,C,huv,hur,hvr,Ne.symm hvr]
    · simp [f,B,C,huv,hur]
