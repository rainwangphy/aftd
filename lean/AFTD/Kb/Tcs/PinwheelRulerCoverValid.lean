import AFTD.Prelude
import AFTD.Kb.Tcs.PadicValNatTwoEqSeparation

/-!
# pinwheel_ruler_cover_valid

Topic: combinatorics   Node: 81cc49437f84

Provenance: formalization of a published result. Source: arXiv:2612.45509 Corollary 4.1

In the ruler schedule of length 2^k - 1, if two slots t < u in Fin (2^k - 1) have the same 2-adic valuation at t + 1 and u + 1, their difference u - t is at least 2^(padicValNat 2 (t + 1)) + 1.
-/

/-- The ruler schedule of length 2^k - 1 satisfies all period constraints. -/
theorem pinwheel_ruler_cover_valid (k : ℕ) : ∀ (t u : Fin (2 ^ k - 1)), t < u → padicValNat 2 (t.val + 1) = padicValNat 2 (u.val + 1) → 2 ^ (padicValNat 2 (t.val + 1)) + 1 ≤ (u : ℕ) - (t : ℕ) := by
  intro t u htu heq
  set j := padicValNat 2 (t.val + 1)
  have hs1 : 1 ≤ t.val + 1 := by omega
  have hs : t.val + 1 < u.val + 1 := by
    have : (t : ℕ) < (u : ℕ) := htu
    omega
  have hsep := padicValNat_two_eq_separation hs1 hs rfl heq.symm
  have hdiff : (u.val + 1) - (t.val + 1) = (u : ℕ) - (t : ℕ) := by omega
  rw [hdiff] at hsep
  have hpow : 2 ^ j + 1 ≤ 2 ^ (j + 1) := by
    calc 2 ^ j + 1 ≤ 2 ^ j + 2 ^ j := by
          have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          omega
        _ = 2 ^ (j + 1) := by rw [pow_succ, mul_two]
  exact le_trans hpow hsep
