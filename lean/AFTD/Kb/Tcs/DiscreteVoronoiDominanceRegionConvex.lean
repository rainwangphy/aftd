import AFTD.Prelude
import AFTD.Kb.Tcs.DiscreteVoronoiDominanceRegion

/-!
# discrete_voronoi_dominance_region_convex

Topic: combinatorics   Node: ac612755e907

Provenance: formalization of a published result. Source: arXiv:2612.43873 Section 5

For any point y and any set S in the Euclidean plane, the discrete Voronoi dominance region D(y, S) is a convex set.
-/

/-- The discrete Voronoi dominance region D(y, S) in the Euclidean plane is convex. -/
theorem discrete_voronoi_dominance_region_convex
    (y : EuclideanSpace ℝ (Fin 2)) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Convex ℝ (discrete_voronoi_dominance_region y S) := by
  have h_inter : discrete_voronoi_dominance_region y S = ⋂ w ∈ S, {x | dist x y < dist x w} := by
    ext x
    simp [discrete_voronoi_dominance_region]
  rw [h_inter]
  refine convex_iInter fun w => convex_iInter fun hw => ?_
  have heq : {x : EuclideanSpace ℝ (Fin 2) | dist x y < dist x w} =
      {x | inner ℝ (w - y) x < (‖w‖ ^ 2 - ‖y‖ ^ 2) / 2} := by
    ext x
    have hd : dist x y < dist x w ↔ dist x y ^ 2 < dist x w ^ 2 := by
      rw [sq_lt_sq, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
    change dist x y < dist x w ↔ inner ℝ (w - y) x < (‖w‖ ^ 2 - ‖y‖ ^ 2) / 2
    rw [hd, dist_eq_norm, dist_eq_norm, norm_sub_sq_real x y, norm_sub_sq_real x w]
    rw [inner_sub_left, real_inner_comm w x, real_inner_comm y x]
    constructor <;> intro h <;> linarith
  rw [heq]
  have hlin : IsLinearMap ℝ (fun x => inner ℝ (w - y) x) :=
    ⟨fun x z => by simp [inner_add_right], fun c x => by simp [inner_smul_right]⟩
  exact convex_halfSpace_lt hlin _
