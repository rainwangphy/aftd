import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassShiftedChainTopOfScale
import AFTD.Kb.Tcs.CyclePowerDyadicHalfClassNoLastLowOfPair
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassShiftedEndgame
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassShiftedFirstBlock
import AFTD.Kb.Tcs.CyclePowerDyadicFarClassLowCornersOfFirstBlock

/-!
# cycle_power_dyadic_full_class_right_shifted_root_is_power

Topic: combinatorics   Node: 4dd72abc1e24

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Extends the shifted chain argument from the previous session using unshifted dyadic ownership and the high corner lemma. No vertex count hypothesis.

Let D = 2^(j+3), G = D/8 and H = D/2. In a tight integer Boolean class model with exact dyadic ownership and ordinary coverage suppose the class at p is full. If 1 ≤ u ≤ G and the class rooted at p+1+u contains p+H+1, then u+1 is a power of two.
-/

theorem cycle_power_dyadic_full_class_right_shifted_root_is_power (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true)
    (u : ℕ) (hu1 : 1 ≤ u) (huj : u ≤ 2^j)
    (hT : x (p + (u : ℤ) + 1) (2^(j+2) - u) = true) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ j+1 ∧ u+1 = 2^i := by
  by_cases hsmall : u = 1
  · exact ⟨1, by omega, by omega, by omega⟩
  let k := Nat.log 2 (u-1)
  have hk : 2^k ≤ u-1 := Nat.pow_log_le_self 2 (by omega)
  have hku : u-1 < 2^(k+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hkj : k < j := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
  have hd : (2:ℕ)^(k+1) = 2*2^k := by ring
  by_cases he : u+1 = 2^(k+1)
  · exact ⟨k+1,by omega,by omega,he⟩
  exfalso
  have hch := cycle_power_dyadic_full_class_shifted_chain_top_of_scale j x htight hexact hcover
    p hfull (k+1) u (by omega) (by omega) (by omega) (by omega) he hT
  rw [show p + ((2^(j+1) : ℕ) : ℤ) + 1 = p+1+((2^(j+1) : ℕ) : ℤ) by omega] at hch
  rw [show p + (u : ℤ) + 1 = p+1+(u : ℤ) by omega] at hT
  have hfull' : ∀ b < 2^(j+3), x (p+1-1) b = true := by simpa using hfull
  have hbl := cycle_power_dyadic_full_class_shifted_first_block j x htight hexact hcover
    (p+1) hfull' u hu1 huj hch hT
  have h2 := cycle_power_dyadic_half_class_no_last_low_of_pair j x htight hexact hcover
    (p+1) u hu1 huj hch hT
  have h3 := cycle_power_dyadic_far_class_low_corners_of_first_block j x htight hexact hcover
    (p+1) u hu1 huj hbl hT
  have hj : (2:ℕ)^(j+1) = 2*2^j := by ring
  exact cycle_power_dyadic_full_class_shifted_endgame j x htight hexact hcover
    (p+1) hfull' u hu1 (by omega) hT h2 h3
