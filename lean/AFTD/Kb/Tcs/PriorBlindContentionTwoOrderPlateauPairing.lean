import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindContentionAllPairsFromThreeCapacity
import AFTD.Kb.Tcs.PriorBlindPoissonLosses

/-!
# prior_blind_contention_two_order_plateau_pairing

Topic: online_algorithms   Node: c957cd5b5ffd

Provenance: original. Related work: OP-3559, the exact pairing part of a question proposed here following the finite Poisson moment reduction prior_blind_exact_poisson_minimax (OP-3532). The unbounded range and the proof are original.

For integer capacity k ≥ 1 and order t ≥ 2, let L_t(k) be the supremum of prior_blind_poisson_losses t k. For each real A > 0 there exists k_A ≥ 1 such that for all integers k ≥ k_A and all even integers 0 ≤ m ≤ Ak, setting t = 3k - 1 + m gives L_t(k) = L_{t+1}(k).
-/

/-- The two-order plateau equality part of OP-3559: L_t(k) = L_{t+1}(k) for t = 3k - 1 + m with m even. -/
theorem prior_blind_contention_two_order_plateau_pairing :
    let L : ℕ → ℕ → ℝ := fun t k => sSup (prior_blind_poisson_losses t k)
    ∀ A : ℝ, 0 < A →
      ∃ (k_A : ℕ) (hkA : 1 ≤ k_A),
        ∀ k : ℕ, k_A ≤ k →
          ∀ m : ℕ, Even m → (m : ℝ) ≤ A * (k : ℝ) →
            let t := 3 * k - 1 + m
            L t k = L (t + 1) k := by
  intro L A _
  refine ⟨1,le_rfl,?_⟩
  intro k hk m hm _
  exact prior_blind_contention_all_pairs_from_three_capacity k m hk hm
