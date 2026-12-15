import AFTD.Prelude
import AFTD.Kb.Tcs.ForestRankAffine

/-!
# forest_difference_rules

Topic: combinatorics   Node: e6501ead7bb7

Provenance: helper lemma. Helper for the obstruction in OP-3677, arXiv:2612.21051, Sections 5, 6 and 8. Subtract linear parts at two base points. Dᵥ f is unchanged by adding a rank-one matrix sharing the left or right factor v, giving invariance under a shear.

For a real forest_rank_affine function f write Dᵥ f(X)=f(X+vvᵀ)−f(X). This difference is again forest_rank_affine, scaling the matrix increment by t scales the difference by t, the differences commute, and D_{w+tv} Dᵥ f = D_w Dᵥ f for all v,w,t.
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

noncomputable def forest_square (v : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  vecMulVec v v

noncomputable def forest_difference (v : Fin 4 → ℝ) (f : Matrix (Fin 4) (Fin 4) ℝ → ℝ) (X : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  f (X + forest_square v) - f X

theorem forest_difference_rules (f : Matrix (Fin 4) (Fin 4) ℝ → ℝ) (hf : forest_rank_affine f) (v : Fin 4 → ℝ) :
    forest_rank_affine (forest_difference v f) ∧
    (∀ X (t : ℝ), f (X + t • forest_square v) = f X + t * forest_difference v f X) ∧
    (∀ w : Fin 4 → ℝ, forest_difference v (forest_difference w f) = forest_difference w (forest_difference v f)) ∧
    (∀ (w : Fin 4 → ℝ) (t : ℝ), forest_difference (w+t • v) (forest_difference v f) = forest_difference w (forest_difference v f)) := by
  constructor
  · intro X
    obtain ⟨L,hL⟩ := hf (X + forest_square v)
    obtain ⟨M,hM⟩ := hf X
    refine ⟨L-M,fun u w => ?_⟩
    simp only [forest_difference,add_right_comm X (vecMulVec u w),hL,hM,LinearMap.sub_apply]
    ring
  refine ⟨?_,?_,?_⟩
  · intro X t
    obtain ⟨L,hL⟩ := hf X
    have h := hL (t • v) v
    rw [smul_vecMulVec,map_smul,smul_eq_mul] at h
    unfold forest_difference forest_square
    rw [hL,h]
    ring
  · intro w
    funext X
    unfold forest_difference
    rw [add_right_comm X]
    ring
  · intro w t
    have left (X : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ) :
        forest_difference v f (X+vecMulVec u v) = forest_difference v f X := by
      obtain ⟨L,hL⟩ := hf X
      unfold forest_difference forest_square
      rw [add_assoc,← add_vecMulVec,hL,hL,hL,add_vecMulVec,map_add]
      ring
    have right (X : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ) :
        forest_difference v f (X+vecMulVec v u) = forest_difference v f X := by
      obtain ⟨L,hL⟩ := hf X
      unfold forest_difference forest_square
      rw [add_assoc,← vecMulVec_add,hL,hL,hL,vecMulVec_add,map_add]
      ring
    funext X
    have he : forest_square (w+t • v) = forest_square w + vecMulVec (t • w) v + vecMulVec v (t • (w+t • v)) := by
      ext i j
      simp [forest_square,vecMulVec_apply]
      ring
    change forest_difference v f (X + forest_square (w+t • v)) - forest_difference v f X =
      forest_difference v f (X+forest_square w) - forest_difference v f X
    rw [he,← add_assoc,← add_assoc,right,left]
