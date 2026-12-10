import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsNearQuarterStepLow
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsNearQuarterStepHigh

/-!
# cycle_power_dyadic_middle_offset_outer_eighths_near_quarter_of_last

Topic: combinatorics   Node: fd69dd247a65

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-09); no claim about the open problem itself.

Let G = 2^(j+1), D = 8G = 2^(j+4), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+4 (x r a says that the class rooted at r contains offset a; no vertex-count hypothesis). Assume (hinner) every class with an offset in [3G, 5G) contains [0, 2G) and [6G, 8G) completely or is exactly the island [0, G) ∪ [3G, 5G) ∪ [7G, 8G); and (hfold) the fold y p a = x p a || x p (a + 4G) has the property one exponent lower: every y p with an offset in [G, 3G) contains [0, G) and [3G, 4G) or equals [0, G/2) ∪ [3G/2, 5G/2) ∪ [7G/2, 4G) on [0, 4G). Let the class x p contain the whole far quarter [6G, 8G) (x p (i + 6G) = true for i < 2G) and the first eighth [0, G). Let x p contain an offset a in [2G, 3G). Assume (hlast) that if x p contains offset 2G then it contains offset 2G - 1. Then x p contains the whole near quarter [0, 2G). This reduces cycle_power_dyadic_middle_offset_outer_eighths_near_quarter to the single offset 2G - 1.
-/

theorem cycle_power_dyadic_middle_offset_outer_eighths_near_quarter_of_last (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (p : ℤ)
    (hquarter : ∀ i < 2^(j+2), x p (i + 3*2^(j+2)) = true)
    (heighth : ∀ i < 2^(j+1), x p i = true)
    (a : ℕ) (ha0 : 2^(j+2) ≤ a) (ha1 : a < 3*2^(j+1)) (hxa : x p a = true)
    (hlast : x p (2^(j+2)) = true → x p (2^(j+2) - 1) = true) :
    ∀ k < 2^(j+2), x p k = true := by
  have h2 : (2:ℕ)^(j+2) = 2*2^(j+1) := by ring
  have hgpos : 0 < 2^(j+1) := by positivity
  have hA : ∀ n, n ≤ a - 2^(j+2) → x p (a - n) = true := by
    intro n
    induction n with
    | zero => intro _; exact hxa
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      rcases cycle_power_dyadic_middle_offset_outer_eighths_near_quarter_step_high j x htight hexact hcover
        hinner hfold p hquarter heighth (a - (n+1)) (by omega) (by omega)
        (by rwa [show a - (n+1) + 1 = a - n by omega]) with h | ⟨h, _⟩
      · exact h
      · omega
  have h2g : x p (2^(j+2)) = true := by
    have := hA (a - 2^(j+2)) (le_refl _)
    rwa [show a - (a - 2^(j+2)) = 2^(j+2) by omega] at this
  have hl := hlast h2g
  have hB : ∀ n, n ≤ 2^(j+1) - 1 → x p (2^(j+2) - 1 - n) = true := by
    intro n
    induction n with
    | zero => intro _; exact hl
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      exact cycle_power_dyadic_middle_offset_outer_eighths_near_quarter_step_low j x htight hexact hcover
        hinner hfold p hquarter heighth (2^(j+2) - 1 - (n+1)) (by omega) (by omega)
        (by rwa [show 2^(j+2) - 1 - (n+1) + 1 = 2^(j+2) - 1 - n by omega])
  intro k hk
  by_cases hkg : k < 2^(j+1)
  · exact heighth k hkg
  · have := hB (2^(j+2) - 1 - k) (by omega)
    rwa [show 2^(j+2) - 1 - (2^(j+2) - 1 - k) = k by omega] at this
