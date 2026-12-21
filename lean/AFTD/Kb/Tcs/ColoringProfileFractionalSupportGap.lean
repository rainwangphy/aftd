import AFTD.Prelude
import AFTD.Tactic.NumBounds
import AFTD.Kb.Tcs.ColoringProfileChargedResidual
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge

/-!
# coloring_profile_fractional_support_gap

Topic: information   Node: d234bea2400a

Provenance: helper lemma. Scalar certificate for coloring_profile_shared_budget toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14. Experiments 71393, 71396. Refutes an intermediate sufficient condition only.

At t=13 and c=6 there exists z>0 with 6z<1 satisfying every integer core inequality, for which coloring_profile_dual_test 13 6 z fails.
-/

theorem coloring_profile_fractional_support_gap :
    ∃ z : ℝ, 0 < z ∧ 6*z < 1 ∧
      (∀ k : ℕ, k < 6 → (k : ℝ)*z ≤ (1-(6-(k : ℝ))*z)^13) ∧
      ¬ coloring_profile_dual_test 13 6 z := by
  let z : ℝ := 42996/1000000
  refine ⟨z,by norm_num [z],by norm_num [z],?_,?_⟩
  · intro k hk
    interval_cases k <;> norm_num [z]
  intro h
  obtain ⟨r,w,l,d,_,_,hsum,hp⟩ := h 0 7 30 (by decide) (by decide) (by decide)
    (by decide) (by decide)
  let s := 1-6*z
  have hs : 0 < s := by norm_num [s,z]
  have he : Real.exp (13*Real.log s + 30*z*((Real.log (s+6*z)-Real.log s)/(6*z))) = s^8 := by
    have h1 : s+6*z = 1 := by unfold s; ring
    rw [h1,Real.log_one,show 13*Real.log s + 30*z*((0-Real.log s)/(6*z)) =
      Real.log (s^8) by rw [Real.log_pow]; norm_num [z]; ring,Real.exp_log (by positivity)]
  have h1 := hp 12 (by decide) (by decide) (by decide) (by decide)
    (480/271*z) (176/127*z) (by norm_num [z]) (by norm_num [z])
    (by norm_num [z]) (by intro hfalse; contradiction)
  have h2 := hp 2 (by decide) (by decide) (by decide) (by decide)
    (5*z) (3*z) (by norm_num [z]) (by norm_num [z]) (by norm_num [z])
    (fun _ => ⟨3,by norm_num⟩)
  have hmin : min (6*z) (7*z) = 6*z := by norm_num [z]
  simp only [Nat.cast_zero,Nat.cast_ofNat,sub_zero,hmin] at h1 h2 hsum
  unfold s at he
  rw [he] at h1 h2
  have hL : (1087 : ℝ)/100 ≤ r*(12/(480/271*z)) + w*(12*(12-1)/(176/127*z)) + l + d*12 := by
    refine le_trans (le_min ?_ ?_) h1
    · norm_num [z,ColoringHarmonic.phi]
      num_ineq
    · norm_num [z]
  have hS : (1091 : ℝ)/1000 ≤ r*(2/(5*z)) + w*(2*(2-1)/(3*z)) + l + d*2 := by
    refine le_trans (le_min ?_ ?_) h2 <;> norm_num [z,ColoringHarmonic.phi]
  norm_num [z] at hsum hL hS
  linarith only [hsum,hL,hS]
