import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsNearQuarterOfLast
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsNearQuarterLast

/-!
# cycle_power_dyadic_middle_offset_outer_eighths_near_quarter

Topic: combinatorics   Node: 6a576177e6fa

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Posed here (RT-1, 2026-12-08); no claim about the open problem itself.

Conjecture (near-quarter half of the outer-eighths case of the fold step; the only part of cycle_power_dyadic_middle_offset_outer_eighths_outer_full still open). Let G = 2^(j+1), D = 8G = 2^(j+4), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+4 (x r a says that the class rooted at r contains offset a; no vertex-count hypothesis). Assume (hinner) every class with an offset in [3G, 5G) contains [0, 2G) and [6G, 8G) completely or is exactly the island [0, G) ∪ [3G, 5G) ∪ [7G, 8G); and (hfold) the fold y p a = x p a || x p (a + 4G) has the property one exponent lower: every y p with an offset in [G, 3G) contains [0, G) and [3G, 4G) or equals [0, G/2) ∪ [3G/2, 5G/2) ∪ [7G/2, 4G) on [0, 4G). Let the class x p contain an offset a in [2G, 3G), no offset in [3G, 5G), the whole far quarter [6G, 8G) (x p (i + 6G) = true for i < 2G) and the first eighth [0, G). Then it contains the whole near quarter [0, 2G): x p k = true for every k < 2G.
-/

-- none

theorem cycle_power_dyadic_middle_offset_outer_eighths_near_quarter (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+4) (x p) =
      (Finset.range (2^(j+4))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+4, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+4)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+4) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+4)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (hinner : ∀ (p : ℤ) (a : ℕ), 3*2^(j+1) ≤ a → a < 5*2^(j+1) → x p a = true →
      (∀ i < 2^(j+2), x p i = true ∧ x p (i + 3*2^(j+2)) = true) ∨
      (∀ b < 2^(j+4), x p b = (decide (b < 2^(j+1)) ||
        (decide (3*2^(j+1) ≤ b) && decide (b < 5*2^(j+1))) || decide (7*2^(j+1) ≤ b))))
    (hfold : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) →
      (x p a || x p (a + 2^(j+3))) = true →
      (∀ i < 2^(j+1), (x p i || x p (i + 2^(j+3))) = true ∧
        (x p (i + 3*2^(j+1)) || x p (i + 3*2^(j+1) + 2^(j+3))) = true) ∨
      (∀ b < 2^(j+3), (x p b || x p (b + 2^(j+3))) = (decide (b < 2^j) ||
        (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (a : ℕ) (ha0 : 2^(j+2) ≤ a) (ha1 : a < 3*2^(j+1)) (hxa : x p a = true)
    (hno : ∀ c, 3*2^(j+1) ≤ c → c < 5*2^(j+1) → x p c = false)
    (hquarter : ∀ i < 2^(j+2), x p (i + 3*2^(j+2)) = true)
    (heighth : ∀ i < 2^(j+1), x p i = true) :
    ∀ k < 2^(j+2), x p k = true := by
  exact cycle_power_dyadic_middle_offset_outer_eighths_near_quarter_of_last j x htight hexact hcover hinner hfold p
    hquarter heighth a ha0 ha1 hxa
    (fun h => cycle_power_dyadic_middle_offset_outer_eighths_near_quarter_last j x htight hexact hcover hinner hfold p
      hquarter heighth hno h)
