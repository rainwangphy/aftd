import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1StepRecourse
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1OnlinePolicyUpper
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1AdversaryLower

/-!
# ordinal_ef1_batch_recourse_tight

Topic: fair_division   Node: e3c67e42ed6c

Provenance: original. Related work: OP-4470, proposed here after OP-4259. Theorem 3.2 of arXiv:2209.03286 maintains ordinary EF1 without adjustments for identical valuations. Theorem 4 of arXiv:2410.23416 rules out irrevocable temporal SD-EF1 for two agents. Here the cost of maintaining the common-order round condition is bounded tightly up to constants for arbitrary batch sizes and every fixed number of agents at least two.

For each number of agents n >= 2, there exist constants c, C > 0 and a threshold T0 depending only on n such that for all T >= T0 and batch sizes h >= 1: (1) there is a causal online policy mapping sequences of order embeddings f_t : Fin (t*h) ↪o Fin ((t+1)*h) for t in Fin T to allocation trajectories x_t : Fin (t*h) -> Fin n for t in Fin (T+1) that maintains an ordinal EF1 round word (injectivity on each quotient block of size n) at every step, depending only at each step t on previous insertions s < t, and changing at most C * h * sqrt(T) old owners at each step t; while (2) there exists a fixed sequence of order embeddings f_t for t in Fin T such that every trajectory of ordinal EF1 round words x_t for t in Fin (T+1) incurs at least c * h * T * sqrt(T) total owner changes summed across all T steps.
-/

/-- Tight per-step and total adjustment cost for ordinal EF1 under batched arrivals with and without foresight (OP-4470). -/
theorem ordinal_ef1_batch_recourse_tight :
    ∀ n : ℕ, 2 ≤ n →
      ∃ (c C : ℝ) (T₀ : ℕ), 0 < c ∧ 0 < C ∧
        ∀ T : ℕ, T₀ ≤ T → ∀ h : ℕ, 1 ≤ h →
          (∃ π : ((t : Fin T) → (Fin (t.val * h) ↪o Fin ((t.val + 1) * h))) →
                 ((t : Fin (T + 1)) → (Fin (t.val * h) → Fin n)),
            (∀ (f g : (t : Fin T) → (Fin (t.val * h) ↪o Fin ((t.val + 1) * h))) (t : Fin (T + 1)),
              (∀ s : Fin T, s.val < t.val → f s = g s) → π f t = π g t) ∧
            (∀ f (t : Fin (T + 1)) (i j : Fin (t.val * h)),
              i.val / n = j.val / n → π f t i = π f t j → i = j) ∧
            ∀ (f : (t : Fin T) → (Fin (t.val * h) ↪o Fin ((t.val + 1) * h))) (t : Fin T),
              ((Finset.univ.filter (fun i : Fin (t.val * h) =>
                π f ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ (f t i) ≠
                π f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i)).card : ℝ) ≤
                C * (h : ℝ) * Real.sqrt (T : ℝ)) ∧
          (∃ f : (t : Fin T) → (Fin (t.val * h) ↪o Fin ((t.val + 1) * h)),
            ∀ x : (t : Fin (T + 1)) → (Fin (t.val * h) → Fin n),
              (∀ (t : Fin (T + 1)) (i j : Fin (t.val * h)),
                i.val / n = j.val / n → x t i = x t j → i = j) →
              c * (h : ℝ) * (T : ℝ) * Real.sqrt (T : ℝ) ≤
                ((∑ t : Fin T, (Finset.univ.filter (fun i : Fin (t.val * h) =>
                  x ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ (f t i) ≠
                  x ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i)).card) : ℝ)) := by
  intro n hn
  obtain ⟨c, hc, L, lower⟩ := ordinal_ef1_adversary_lower n hn
  obtain ⟨C, hC, U, upper⟩ := ordinal_ef1_online_policy_upper n hn
  refine ⟨c, C, max L U, hc, hC, ?_⟩
  intro T hT h hh
  exact ⟨upper T (le_of_max_le_right hT) h hh, lower T (le_of_max_le_left hT) h hh⟩
