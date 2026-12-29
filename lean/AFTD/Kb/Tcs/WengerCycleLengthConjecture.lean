import AFTD.Prelude
import AFTD.Kb.Tcs.WengerGraph
import AFTD.Kb.Tcs.WengerCycleLengthLowerBound
import AFTD.Kb.Tcs.WengerCycleLengthOdd
import AFTD.Kb.Tcs.WengerCycleLengthBinaryHighDimension
import AFTD.Kb.Tcs.WengerBinaryLowDimensionLongCycles

/-!
# wenger_cycle_length_conjecture

Topic: graphs   Node: 7f48b5ab8f87

Provenance: formalization of a published result. Source: Wang, Lazebnik and Thomason, On some cycles in Wenger graphs, https://doi.org/10.1007/s10255-020-0927-2, as stated in F. Yang, H. Cai, C. Zhang and Q. Sun, On the cycle-length conjecture for Wenger graphs over sufficiently large finite fields, https://arxiv.org/pdf/2612.38329#page=2, Conjecture 1.

For every finite field F of order q at least 3 and all natural numbers n and k with 1 ≤ n ≤ q − 1, 4 ≤ k ≤ q^(n+1) and k ≠ 5, the Wenger graph wengerGraph n F has a simple cycle of length 2k, meaning there exist a vertex x and a closed walk from x to x that is a cycle of that length.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem wenger_cycle_length_conjecture (F : Type*) [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) (n : ℕ) (hn : 1 ≤ n) (hnq : n ≤ Fintype.card F - 1)
    (k : ℕ) (hk : 4 ≤ k) (hkq : k ≤ Fintype.card F ^ (n + 1)) (hk5 : k ≠ 5) :
    ∃ (x : (Fin (n + 1) → F) ⊕ (Fin (n + 1) → F)) (p : (wengerGraph n F).Walk x x),
      p.IsCycle ∧ p.length = 2 * k := by
  have hp := CharP.char_is_prime F (ringChar F)
  by_cases b : ringChar F = 2
  · have : CharP F 2 := b ▸ (inferInstance : CharP F (ringChar F))
    by_cases high : 3 ≤ n
    · exact wenger_cycle_length_binary_high_dimension F n k high (by omega) hk hkq hk5
    by_cases short : k ≤ (2*Fintype.card F+1)*Fintype.card F^(n-1)
    · exact wenger_cycle_length_lower_bound F hq n hn hnq k hk short hk5
    have h := Nat.mul_le_mul_left (2*Fintype.card F+1)
      (Nat.one_le_pow (n-1) (Fintype.card F) (by omega))
    rw [mul_one] at h
    exact wenger_binary_low_dimension_long_cycles F hq n k (by omega) (by omega) hkq
  exact wenger_cycle_length_odd F (ringChar F) hp (by have := hp.two_le; omega)
    n k hn (by omega) hk hkq hk5
