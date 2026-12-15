import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583QuarticMoments

/-!
# op3583_quartic_design

Topic: combinatorics   Node: 3b5251e34fcc

Provenance: helper lemma. Helper for the eighth-power case of OP-3583, arXiv:2612.17520, Conjecture 4.3.

When all v_i have unit norm and z_i = 1, the four weighted moment identities for the normalized constant quartic potential imply the spherical design moment formula through degree four.
-/

open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

theorem op3583_quartic_design {d N : ℕ} (hd : 2 ≤ d)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (z : Fin N → ℝ)
    (t : ℝ) (ht : 0 < t)
    (hc : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
      (∑ i, (z i - t * inner ℝ x (v i))^4) = K) (hN : 0 < N)
    (hv : ∀ i, ‖v i‖ = 1) (hz : ∀ i, z i = 1) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, (inner ℝ u (v i)) ^ j) =
        if Even j then (N : ℝ) * ∏ l ∈ Finset.range (j/2),
          ((2*(l : ℝ)+1) / ((d : ℝ)+2*(l : ℝ))) else 0 := by
  intro j hj hj' u hu
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨h1,h2,h3,h4⟩ := op3583_quartic_moments hd v z t ht hc hN u hu
  simp only [hz,hv,one_pow,mul_one,one_mul] at h1 h2 h3 h4
  rw [← mul_sum] at h1 h2
  have h1' := (mul_eq_zero.mp h1).resolve_left (by positivity)
  have h2' := (mul_eq_zero.mp h2).resolve_left (by positivity)
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h2'
  rw [sum_sub_distrib,← mul_sum,← mul_sum,h1',mul_zero,sub_zero] at h3
  have h3' := (mul_eq_zero.mp h3).resolve_left (by positivity)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h4
  interval_cases j
  · simpa using h1'
  · norm_num [Finset.prod_range_succ]
    field_simp
    linarith
  · rw [if_neg (show ¬ Even 3 by decide)]
    exact h3'
  · norm_num [Finset.prod_range_succ]
    field_simp
    apply mul_left_cancel₀ (by positivity : (d : ℝ)+4 ≠ 0)
    linear_combination (d : ℝ) * h4 + 6*((d : ℝ)+2) * h2'
