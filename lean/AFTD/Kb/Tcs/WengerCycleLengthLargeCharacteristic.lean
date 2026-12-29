import AFTD.Prelude
import AFTD.Kb.Tcs.WengerCycleLengthLowerBound
import AFTD.Kb.Tcs.WengerUniformLongCycles
import AFTD.Kb.Tcs.WengerGraph

/-!
# wenger_cycle_length_large_characteristic

Topic: graphs   Node: 255b8d5a5d92

Provenance: original. Related work: OP-4398, IN-3367. arXiv:2612.38329, Conjecture 1. Corollary of Theorem 1.1 and the uniform long-cycle result wenger_uniform_long_cycles.

Let F be a finite field of size q ≥ 3 and prime characteristic p ≥ 7. For any natural n,k with 1 ≤ n ≤ q−1, 4 ≤ k ≤ q^(n+1) and k ≠ 5, the graph wengerGraph n F contains a simple cycle of length 2k, witnessed by a closed walk of that length which is a cycle.
-/

theorem wenger_cycle_length_large_characteristic (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [CharP F p] (hp : p.Prime) (hp7 : 7 ≤ p)
    (hq : 3 ≤ Fintype.card F) (n : ℕ) (hn : 1 ≤ n) (hnq : n ≤ Fintype.card F - 1)
    (k : ℕ) (hk : 4 ≤ k) (hkq : k ≤ Fintype.card F ^ (n + 1)) (hk5 : k ≠ 5) :
    ∃ (x : (Fin (n + 1) → F) ⊕ (Fin (n + 1) → F)) (p : (wengerGraph n F).Walk x x),
      p.IsCycle ∧ p.length = 2 * k := by
  by_cases short : k ≤ (2*Fintype.card F+1)*Fintype.card F^(n-1)
  · exact wenger_cycle_length_lower_bound F hq n hn hnq k hk short hk5
  exact wenger_uniform_long_cycles F p hp hp7 n k hn (by omega) (lt_of_not_ge short) hkq
