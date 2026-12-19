import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassRightShiftedRootIsPower

/-!
# cycle_power_dyadic_full_class_right_no_shifted_power

Topic: combinatorics   Node: 05c6dad2228f

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the shifted power case of cycle_power_dyadic_full_class_right_no_inner_offset. Adapts cycle_power_dyadic_full_class_shifted_chain_top and the shifted endgame.

Write G = 2^j, Q = 2G, H = 4G and D = 8G. In a tight integer Boolean class model with exact dyadic ownership and ordinary coverage, suppose the class at p is full. For every 1 ≤ i ≤ j the class at p+1+2^i omits vertex p+H+1. This is the shifted power case of the right inner offset question.
-/

theorem cycle_power_dyadic_full_class_right_no_shifted_power (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true)
    (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j)
    : x (p + ((2^i : ℕ) : ℤ) + 1) (2^(j+2) - 2^i) = false := by
  cases hT : x (p + ((2^i : ℕ) : ℤ) + 1) (2^(j+2) - 2^i)
  · rfl
  exfalso
  obtain ⟨k,_,_,hk⟩ := cycle_power_dyadic_full_class_right_shifted_root_is_power j x
    htight hexact hcover p hfull (2^i) Nat.one_le_two_pow (Nat.pow_le_pow_right (by norm_num) hij) hT
  have he : 2 ≤ 2^i := Nat.one_lt_two_pow (by omega)
  have hlt : i < k := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
  have hle : (2:ℕ)^(i+1) ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hlt
  rw [pow_succ] at hle
  omega
