import AFTD.Prelude
import AFTD.Kb.Tcs.WengerTernaryExtensionLongCycles
import AFTD.Kb.Tcs.WengerSmallBoundaryLongCycles
import AFTD.Kb.Tcs.WengerFiveExtensionLongCycles
import AFTD.Kb.Tcs.WengerCycleLengthLowerBound
import AFTD.Kb.Tcs.WengerCycleLengthLargeCharacteristic
import AFTD.Kb.Tcs.WengerPrimeDimensionOneLong
import AFTD.Kb.Tcs.WengerPrimeLongCycles
import AFTD.Kb.Tcs.WengerExtensionRowCycles
import AFTD.Kb.Tcs.WengerGraph

/-!
# wenger_cycle_length_odd

Topic: graphs   Node: 687d9029c571

Provenance: original. Related work: IN-3367, OP-4398. arXiv:2612.38329, Conjecture 1 and Theorems 1.1–1.2. Uniform result for all odd prime powers, including growing dimension. See the campaign notes on the short interval, turns, and odd extension fields.

For every finite field F of prime characteristic p ≥ 3 and order q and all natural numbers n and k with 1 ≤ n, n+1 ≤ q, 4 ≤ k ≤ q^(n+1) and k ≠ 5, the graph wengerGraph n F contains a simple cycle of length 2k.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem wenger_cycle_length_odd (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [CharP F p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (n k : ℕ) (hn : 1 ≤ n) (hnq : n+1 ≤ Fintype.card F)
    (hk : 4 ≤ k) (hu : k ≤ Fintype.card F ^ (n+1)) (hk5 : k ≠ 5) :
    ∃ (a : (Fin (n+1) → F) ⊕ (Fin (n+1) → F)) (w : (wengerGraph n F).Walk a a),
      w.IsCycle ∧ w.length = 2*k := by
  have card : Fintype.card F = p ∨ p^2 ≤ Fintype.card F := by
    have : Fact p.Prime := ⟨hp⟩
    let := ZMod.algebra F p
    have eq : Fintype.card F = p^Module.finrank (ZMod p) F := by
      rw [Module.card_eq_pow_finrank (K := ZMod p),ZMod.card]
    rw [eq] at hnq ⊢
    by_cases b : 2 ≤ Module.finrank (ZMod p) F
    · exact Or.inr (Nat.pow_le_pow_right (by omega) b)
    interval_cases Module.finrank (ZMod p) F
    · rw [pow_zero] at hnq
      omega
    exact Or.inl (pow_one _)
  have hq : 3 ≤ Fintype.card F := by
    have : 3^2 ≤ p^2 := Nat.pow_le_pow_left hp3 _
    omega
  by_cases large : 7 ≤ p
  · exact wenger_cycle_length_large_characteristic F p hp large hq n hn (by omega) k hk hu hk5
  have small : p = 3 ∨ p = 5 := by interval_cases p <;> first | exact Or.inl rfl | exact Or.inr rfl | norm_num at hp
  by_cases low : k ≤ (2*Fintype.card F+1)*Fintype.card F^(n-1)
  · exact wenger_cycle_length_lower_bound F hq n hn (by omega) k hk low hk5
  have high := lt_of_not_ge low
  by_cases below : n+1 < p
  · rcases card with eq | sq
    · rw [eq] at high hu
      by_cases one : n = 1
      · subst n
        rw [Nat.sub_self,pow_zero,mul_one] at high
        exact wenger_prime_dimension_one_long F p hp eq k hp3 high hu
      have pow := Nat.pow_le_pow_right (show 0 < p by omega) (show 1 ≤ n-1 by omega)
      rw [pow_one] at pow
      apply wenger_prime_long_cycles F p hp eq n k (by omega) (by omega) _ hu
      rw [pow_two]
      exact lt_of_le_of_lt (Nat.mul_le_mul (by omega) pow) high
    have low' := Nat.mul_le_mul_left (2*Fintype.card F+1)
      (Nat.one_le_pow (n-1) (Fintype.card F) (by omega))
    rw [mul_one] at low'
    exact wenger_extension_row_cycles F p hp hp3 sq n k hn below
      (by rcases small with rfl|rfl <;> norm_num at sq ⊢ <;> omega) hu
  rcases small with rfl | rfl
  · exact wenger_ternary_extension_long_cycles F card n k (by omega) hnq high hu
  rcases card with eq | sq
  · exact wenger_small_boundary_long_cycles F n k (by omega) (by omega) high hu
  exact wenger_five_extension_long_cycles F sq n k (by omega) hnq high hu
