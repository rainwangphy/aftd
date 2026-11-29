import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicRegularContinuationRightNextPairedPow
import AFTD.Kb.Tcs.CyclePowerDyadicRegularContinuationRightNextPairedHigh
import AFTD.Kb.Tcs.CyclePowerDyadicRegularContinuationRightBitOne
import AFTD.Kb.Tcs.CyclePowerDyadicRegularContinuationRightLowCorners
import AFTD.Kb.Tcs.CyclePowerDyadicRegularContinuationRightRankPartner
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassInteriorFalseOfRootChildren
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight

/-!
# cycle_power_dyadic_regular_continuation_right_next_paired_of_middle

Topic: combinatorics   Node: 3e0a1c312ba9

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Reduces the stated cycle_power_dyadic_regular_continuation_right_next_paired to cycle_power_dyadic_regular_continuation_right_next_paired_middle.

Conditional form of the pairing step. Let t ≥ 2 and D = 2^(t+1). In a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent t+1 with exactly t+2 active classes at every vertex, suppose that for every root r with p0 - 3·2^t ≤ r ≤ p0: if p0 - r is even, the class rooted at r contains offset 1 and its offsets come in consecutive pairs (2i and 2i+1 both in or both out, i < 2^t); if p0 - r is odd, that class consists of its two endpoints only. If moreover (hypothesis on this model) every pair (2i, 2i+1) of the class rooted at p0+2 with 2 ≤ i < 2^t, 2i not a power of two and not of the form D - 2^k, is paired, then every pair (2i, 2i+1), i < 2^t, of that class is paired (the conclusion of cycle_power_dyadic_regular_continuation_right_next_paired).
-/

theorem cycle_power_dyadic_regular_continuation_right_next_paired_of_middle (t : ℕ) (ht : 2 ≤ t)
    (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (t+1) (x p) =
      (Finset.range (2^(t+1))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < t+1, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(t+1)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(t+1) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(t+1)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hcount : ∀ v : ℤ, (Finset.range (2^(t+1))).sum (fun a =>
      (x (v-(a : ℤ)) a).toNat) = (t+1)+1)
    (p0 : ℤ)
    (hreg : ∀ r : ℤ, p0 - 3*2^t ≤ r → r ≤ p0 →
      ((p0 - r) % 2 = 0 → x r 1 = true ∧ ∀ i < 2^t, x r (2*i) = x r (2*i+1)) ∧
      ((p0 - r) % 2 = 1 → ∀ a, 0 < a → a < 2^(t+1) - 1 → x r a = false))
    (hmid : ∀ i < 2^t, 2 ≤ i → (∀ k, 2*i ≠ 2^k) → (∀ k, 2*i + 2^k ≠ 2^(t+1)) →
      x (p0+2) (2*i) = x (p0+2) (2*i+1)) :
    ∀ i < 2^t, x (p0+2) (2*i) = x (p0+2) (2*i+1) := by
  have hb1 := cycle_power_dyadic_regular_continuation_right_bit_one t ht x htight hexact hcount p0 hreg
  have hend1 : ∀ a, 0 < a → a < 2^(t+1) - 1 → x (p0+1) a = false := by
    refine cycle_power_dyadic_tight_class_interior_false_of_root_children (t+1) (by omega) (x (p0+1))
      (htight (p0+1)) ?_ ?_
    · intro j hj1 hjm
      rcases Nat.lt_or_ge j 2 with hj | hj
      · have : j = 1 := by omega
        subst this
        simpa using hb1.1
      · exact cycle_power_dyadic_regular_continuation_right_low_corners t ht x htight hexact hcover
          hcount p0 hreg j hj (by omega)
    · intro j hj1 hjm
      exact cycle_power_dyadic_regular_continuation_right_rank_partner t (by omega) x hexact p0 hreg j
        hj1 (by omega)
  have hpow := cycle_power_dyadic_regular_continuation_right_next_paired_pow t ht x htight hexact
    hcover hcount p0 hreg hend1
  have hhigh := cycle_power_dyadic_regular_continuation_right_next_paired_high t ht x htight hexact
    hcover hcount p0 hreg hend1
  have hD : (2:ℕ)^(t+1) = 2 * 2^t := by rw [pow_succ]; ring
  have h0 : x (p0+2) 0 = true := by
    have h := hexact 0 (by omega) (p0+2)
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, sub_zero,
      Nat.zero_add] at h
    revert h
    generalize x (p0+2) 0 = u
    cases u <;> simp
  intro i hi
  rcases Nat.lt_or_ge i 1 with hi0 | hi1
  · have : i = 0 := by omega
    subst this
    rw [h0, hb1.2]
  by_cases hp : ∃ k, 2*i = 2^k
  · obtain ⟨k, hk⟩ := hp
    have hk1 : 1 ≤ k := by
      rcases Nat.lt_or_ge k 1 with h | h
      · have : k = 0 := by omega
        subst this; rw [pow_zero] at hk; omega
      · exact h
    have hkt : k ≤ t := by
      by_contra hc
      have : 2^(t+1) ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rcases Nat.lt_or_ge k t with hlt | hge
    · rw [hk]; exact hpow k hk1 hlt
    · have hkt' : k = t := by omega
      subst hkt'
      have := hhigh k hk1 le_rfl
      rw [show 2^(k+1) - 2^k = 2^k by omega] at this
      rw [hk]; exact this
  by_cases hq : ∃ k, 2*i + 2^k = 2^(t+1)
  · obtain ⟨k, hk⟩ := hq
    have hk1 : 1 ≤ k := by
      rcases Nat.lt_or_ge k 1 with h | h
      · have : k = 0 := by omega
        subst this; rw [pow_zero] at hk; omega
      · exact h
    have hkt : k ≤ t := by
      by_contra hc
      have : 2^(t+1) ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have := hhigh k hk1 hkt
    rw [show 2^(t+1) - 2^k = 2*i by omega] at this
    exact this
  · push Not at hp hq
    have hi2 : 2 ≤ i := by
      rcases Nat.lt_or_ge i 2 with h | h
      · exact absurd (show 2*i = 2^1 by omega) (hp 1)
      · exact h
    exact hmid i hi hi2 hp hq
