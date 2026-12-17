import AFTD.Prelude
import AFTD.Kb.Tcs.HomRoundScoreBound
import AFTD.Kb.Tcs.IoEstimate
import AFTD.Kb.Tcs.IoRoundScoreBound

/-!
# regret_transfer_strong_to_io_and_hom

Topic: online_algorithms   Node: 99e8ded1599a

Provenance: formalization of a published result. Source: arXiv:2612.23967 Lemma 1

Fix dimension d ≥ 1, target vector w with ‖w‖ ≤ 1, and horizon T ≥ 0. Given any sequence of queries p_t, the reductions to homogeneous play (with replies v_t satisfying ‖v_t‖ ≤ 1 and ⟨io_estimate(p_t), v_t⟩ ≤ 0 ≤ ⟨w, v_t⟩) and online inverse linear optimization (with menus X_t in the unit ball, learner choices x_hat_t maximizing ⟨io_estimate(p_t), ·⟩, expert choices x_star_t maximizing ⟨w, ·⟩, and replies g_t = (x_star_t - x_hat_t)/2) induce legal strong replies satisfying ‖g_t‖ ≤ 1, ‖v_t‖ ≤ 1, and ⟨w - p_t, ·⟩ ≥ 0, and achieve cumulative regret bounds Reg_T^hom ≤ Reg_T^str and Reg_T^IO ≤ 2 * Reg_T^str.
-/

/-- Regret transfer from strong separation to homogeneous play and online inverse optimization (arXiv:2612.23967, Lemma 1). -/
theorem regret_transfer_strong_to_io_and_hom {d : ℕ} (hd : 1 ≤ d)
    (w : EuclideanSpace ℝ (Fin d)) (hw : ‖w‖ ≤ 1)
    (T : ℕ) (p : Fin T → EuclideanSpace ℝ (Fin d))
    (X : Fin T → Set (EuclideanSpace ℝ (Fin d)))
    (x_star x_hat : Fin T → EuclideanSpace ℝ (Fin d))
    (hx_star_in : ∀ t, x_star t ∈ X t)
    (hx_hat_in : ∀ t, x_hat t ∈ X t)
    (hX_bound : ∀ t, ∀ x ∈ X t, ‖x‖ ≤ 1)
    (hx_hat_max : ∀ t, ∀ x ∈ X t, @inner ℝ _ _ (io_estimate hd (p t)) x ≤ @inner ℝ _ _ (io_estimate hd (p t)) (x_hat t))
    (hx_star_max : ∀ t, ∀ x ∈ X t, @inner ℝ _ _ w x ≤ @inner ℝ _ _ w (x_star t))
    (v : Fin T → EuclideanSpace ℝ (Fin d))
    (hv_norm : ∀ t, ‖v t‖ ≤ 1)
    (hv_sep : ∀ t, @inner ℝ _ _ (io_estimate hd (p t)) (v t) ≤ 0)
    (hw_v : ∀ t, 0 ≤ @inner ℝ _ _ w (v t)) :
    let g_io : Fin T → EuclideanSpace ℝ (Fin d) := fun t => (1 / 2 : ℝ) • (x_star t - x_hat t)
    let r_io : Fin T → ℝ := fun t => @inner ℝ _ _ (w - p t) (g_io t)
    let r_hom : Fin T → ℝ := fun t => @inner ℝ _ _ (w - p t) (v t)
    (∀ t, ‖g_io t‖ ≤ 1 ∧ 0 ≤ r_io t) ∧
    (∀ t, ‖v t‖ ≤ 1 ∧ 0 ≤ r_hom t) ∧
    (∑ t : Fin T, @inner ℝ _ _ w (x_star t - x_hat t) ≤ 2 * ∑ t : Fin T, r_io t) ∧
    (∑ t : Fin T, @inner ℝ _ _ w (v t) ≤ ∑ t : Fin T, r_hom t) := by
  intro g_io r_io r_hom
  have h_io : ∀ t, ‖g_io t‖ ≤ 1 ∧ 0 ≤ r_io t ∧ @inner ℝ _ _ w (x_star t - x_hat t) ≤ 2 * r_io t := by
    intro t
    exact io_round_score_bound hd w (p t) (X t) (x_star t) (x_hat t)
      (hx_star_in t) (hx_hat_in t) (hX_bound t) (hx_hat_max t) (hx_star_max t)
  have h_hom : ∀ t, ‖v t‖ ≤ 1 ∧ 0 ≤ r_hom t ∧ @inner ℝ _ _ w (v t) ≤ r_hom t := by
    intro t
    exact hom_round_score_bound hd w (p t) (v t) (hv_norm t) (hv_sep t) (hw_v t)
  refine ⟨fun t => ⟨(h_io t).1, (h_io t).2.1⟩,
          fun t => ⟨(h_hom t).1, (h_hom t).2.1⟩,
          ?_, ?_⟩
  · calc ∑ t : Fin T, @inner ℝ _ _ w (x_star t - x_hat t)
        ≤ ∑ t : Fin T, (2 * r_io t) := Finset.sum_le_sum (fun t _ => (h_io t).2.2)
      _ = 2 * ∑ t : Fin T, r_io t := by rw [Finset.mul_sum]
  · exact Finset.sum_le_sum (fun t _ => (h_hom t).2.2)
