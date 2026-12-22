import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040CoordinatePositiveConvex

/-!
# op4040_inverse_coordinate_link

Topic: combinatorics   Node: 079d25986e8e

Provenance: helper lemma. OP-4040. IN-2560. Mixed radial midpoint construction for constant distance sums related to arXiv:2612.17520 and arXiv:2612.00830.

For the positive inverse ρ of the mixed coordinate the function h=1/sinh²(ρ) is positive and continuous and satisfies h^p/(1+h)^(p−1)=a and cosh²(ρ)=1+1/h on the positive ray.
-/

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
open Real Filter Topology

theorem op4040_inverse_coordinate_link (p : ℕ) (hp : 2 ≤ p)
    (ρ : ℝ → ℝ) (hρ : ∀ a : ℝ, 0 < a → 0 < ρ a)
    (he : ∀ a : ℝ, 0 < a → a*(Real.sinh (ρ a))^2*(Real.cosh (ρ a))^(2*(p-1))=1) :
    let h := fun a => ((Real.sinh (ρ a))^2)⁻¹
    ContinuousOn h (Set.Ioi 0) ∧ ∀ a : ℝ, 0 < a → 0 < h a ∧
      (h a)^p/(1+h a)^(p-1) = a ∧ (Real.cosh (ρ a))^2 = 1 + (h a)⁻¹ := by
  intro h
  have c : ContinuousOn ρ (Set.Ioi 0) := by
    simpa only [interior_Ioi] using (op4040_coordinate_positive_convex p hp ρ hρ he).continuousOn_interior
  have e (a : ℝ) (ha : 0 < a) : 0 < (sinh (ρ a))^2 := pow_pos (sinh_pos_iff.mpr (hρ a ha)) _
  refine ⟨((Real.continuous_sinh.comp_continuousOn c).pow 2).inv₀ (fun a ha => (e a ha).ne'),?_⟩
  intro a ha
  have ps := e a ha
  refine ⟨inv_pos.mpr ps, ?_,by simp [h,cosh_sq']⟩
  have hs := sinh_pos_iff.mpr (hρ a ha)
  have hc := cosh_pos (ρ a)
  have v := he a ha
  rw [pow_mul] at v
  have t : 1+h a = cosh (ρ a)^2 / sinh (ρ a)^2 := by
    unfold h; rw [cosh_sq]; field_simp
  rw [t,div_pow,show (h a)^p=(h a)^(p-1)*h a by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]]
  unfold h
  rw [inv_pow]
  field_simp
  linarith only [v]
