import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjection
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjectionModel
import AFTD.Kb.Tcs.CyclePowerDyadicFullPairCanonical

/-!
# cycle_power_dyadic_outer_blocks_canonical_between

Topic: combinatorics   Node: 8ddeaf21b0d3

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-01); no claim about the open problem itself.

Projected form of cycle_power_dyadic_full_pair_canonical. Let k ≤ M. In a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent M+1 (x r a: the class rooted at r contains offset a; no vertex-count hypothesis), suppose the classes rooted at p0 and p0 + 2^(k+1) contain all their outer offsets a and 2^(M+1)-1-a for a < 2^k. Then for every v ≤ k and 0 < s < 2^(k+1) with s mod 2^(v+1) = 2^v, and every a < 2^k, the class rooted at p0 + s contains offset a exactly when a < 2^v, and contains offset 2^(M+1)-1-a exactly when a < 2^v.
-/

theorem cycle_power_dyadic_outer_blocks_canonical_between (M k : ℕ) (hk : k ≤ M) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (M+1) (x p) =
      (Finset.range (2^(M+1))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < M+1, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(M+1)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(M+1) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(M+1)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p0 : ℤ) (h0 : ∀ a < 2^k, x p0 a = true ∧ x p0 (2^(M+1) - 1 - a) = true)
    (h1 : ∀ a < 2^k, x (p0 + 2^(k+1)) a = true ∧ x (p0 + 2^(k+1)) (2^(M+1) - 1 - a) = true) :
    ∀ v ≤ k, ∀ s : ℕ, 0 < s → s < 2^(k+1) → s % 2^(v+1) = 2^v → ∀ a < 2^k,
      x (p0 + s) a = decide (a < 2^v) ∧ x (p0 + s) (2^(M+1) - 1 - a) = decide (a < 2^v) := by
  have hkM : 2^(k+1) ≤ 2^(M+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e1 : (2:ℕ)^(k+1) = 2 * 2^k := by ring
  set z : ℤ → ℕ → Bool := fun q => cycle_power_dyadic_outer_projection (M+1) k (x q) with hzdef
  have hzval : ∀ q b, z q b = if b < 2^k then x q b else x q (b + 2^(M+1) - 2^(k+1)) := by
    intro q b; rfl
  obtain ⟨hzt, hze, hzc⟩ := cycle_power_dyadic_outer_projection_model M k hk x htight hexact hcover
  have hzfull : ∀ q, (∀ a < 2^k, x q a = true ∧ x q (2^(M+1) - 1 - a) = true) →
      ∀ b < 2^(k+1), z q b = true := by
    intro q hq b hb
    rw [hzval]; split_ifs with hbk
    · exact (hq b hbk).1
    · have := (hq (2^(k+1) - 1 - b) (by omega)).2
      rwa [show 2^(M+1) - 1 - (2^(k+1) - 1 - b) = b + 2^(M+1) - 2^(k+1) by omega] at this
  have F := cycle_power_dyadic_full_pair_canonical k z hzt hze hzc p0 (hzfull _ h0) (hzfull _ h1)
  intro v hv s hs0 hs hmod a ha
  have hvle : 2^v ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hv
  constructor
  · have := F v hv s hs0 hs hmod a (by omega)
    rw [hzval, if_pos ha] at this
    rw [this]
    have hB : ¬ (2^(k+1) - 2^v ≤ a) := by omega
    rw [decide_eq_false hB, Bool.or_false]
  · have := F v hv s hs0 hs hmod (2^(k+1) - 1 - a) (by omega)
    rw [hzval, if_neg (by omega), show 2^(k+1) - 1 - a + 2^(M+1) - 2^(k+1) = 2^(M+1) - 1 - a by omega] at this
    rw [this]
    have hA : ¬ (2^(k+1) - 1 - a < 2^v) := by omega
    rw [decide_eq_false hA, Bool.false_or]
    by_cases hc : a < 2^v
    · rw [decide_eq_true hc, decide_eq_true (show 2^(k+1) - 2^v ≤ 2^(k+1) - 1 - a by omega)]
    · rw [decide_eq_false hc, decide_eq_false (show ¬ (2^(k+1) - 2^v ≤ 2^(k+1) - 1 - a) by omega)]
