import AFTD.Prelude
import AFTD.Kb.Tcs.WseptStaircaseLK
import AFTD.Kb.Tcs.WseptIntegralCost
import AFTD.Kb.Tcs.IsGreedyAssignment
import AFTD.Kb.Tcs.BernoulliMeanWeightListCost
import AFTD.Kb.Tcs.WseptIntegralBoundAtMinimum
import AFTD.Kb.Tcs.WseptThreeWaveSharpness
import AFTD.Kb.Tcs.WseptLevelMinimum
import AFTD.Kb.Tcs.WseptLevelWindow

/-!
# wsept_high_variance_joint_sharpness

Topic: approximation   Node: dd07d9e7c807

Provenance: formalization of a published result. Source: AFTD OP-3624, joint sharpness conjecture for high-variance WSEPT, posed here following AFTD OP-3556 and OP-3182. Related literature is M. von Aspern, A. S. Schulz and E. Vairo, Via a New LP Relaxation, arXiv:2611.30731, Theorem 3 and Lemma 4. The authors give an LP bound. The staircase and simultaneous reverse-list sharpness are AFTD's conjecture.

For every real q with 0 < q ≤ 1/2 there is a natural k ≥ 2 minimizing wsept_staircase_L_k k q among all natural indices at least 2. Write R = 1 + 1/(2 q L_k(q)). Both of the following hold for this R. For all positive machine and job counts m,n, all nonnegative real length vectors p on Fin n and all assignments G,M to Fin m with G greedy in index order, wsept_integral_cost q p G is at most R times wsept_integral_cost q p M. Also for every real ε > 0 there are positive machine and job counts m,n and strictly positive real sizes b on Fin n for which the expected list cost bernoulli_mean_weight_list_cost m n q b is at least R−ε times the corresponding expected list cost with b reversed. Here the list costs use independent jobs taking their size with probability q and zero otherwise, weighted by their means.
-/

theorem wsept_high_variance_joint_sharpness (q : ℝ) (hq : 0 < q) (hu : q ≤ 1 / 2) :
    ∃ k : ℕ, 2 ≤ k ∧ (∀ j : ℕ, 2 ≤ j → wsept_staircase_L_k k q ≤ wsept_staircase_L_k j q) ∧
      (let R := 1 + 1 / (2 * q * wsept_staircase_L_k k q)
       (∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) →
         ∀ G M : Fin n → Fin m, is_greedy_assignment p G →
           wsept_integral_cost q p G ≤ R * wsept_integral_cost q p M) ∧
       (∀ ε : ℝ, 0 < ε → ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧
         ∃ b : Fin n → ℝ, (∀ j, 0 < b j) ∧
           (R - ε) * bernoulli_mean_weight_list_cost m n q (fun j => b j.rev) ≤
             bernoulli_mean_weight_list_cost m n q b)) := by
  obtain ⟨k,hk,hmin⟩ := wsept_level_minimum q hq
  have h := wsept_level_window q hq hu k hk hmin
  exact ⟨k,hk,hmin,wsept_integral_bound_at_minimum q hq hu k hk hmin,
    wsept_three_wave_sharpness q hq hu k hk (le_trans (by norm_num : (1:ℝ) ≤ 3) h.1)⟩
