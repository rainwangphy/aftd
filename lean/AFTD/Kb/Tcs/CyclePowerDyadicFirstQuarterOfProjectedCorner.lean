import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjection
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjectionMiddleFull
import AFTD.Kb.Tcs.CyclePowerDyadicCornersImpInitialSegment

/-!
# cycle_power_dyadic_first_quarter_of_projected_corner

Topic: combinatorics   Node: 095ad5d4dcec

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the cycle-power equivalence covering problem, in the integer class model with no count or periodicity hypothesis.

Consider tight integer Boolean class models with exact dyadic ownership and full ordinary pair coverage. Let G = 2^j. Assume at exponent n+3 for all n ≥ 1 with n+1 = j that every class meeting the middle half in every such model has full outer quarters or is the island consisting of the two outer eighths and the central quarter. Let j ≥ 1. Any class in a model of width 8G that contains offset 2G−1 contains the entire first quarter.
-/

theorem cycle_power_dyadic_first_quarter_of_projected_corner (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (ih : ∀ n : ℕ, 1 ≤ n → n+1=j → ∀ y : ℤ → ℕ → Bool,
      (∀ p, cycle_power_dyadic_class_weight (n+3) (y p) =
        (Finset.range (2^(n+3))).sum (fun a => (y p a).toNat)) →
      (∀ l < n+3, ∀ v : ℤ, (Finset.range (2^l)).sum (fun a =>
        (y (v-(a : ℤ)) a && y (v-(a : ℤ)) (a+2^(n+3)-2^l)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(n+3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(n+3)-d ∧ y (v-(a : ℤ)) a = true ∧ y (v-(a : ℤ)) (a+d) = true) →
      ∀ (q : ℤ) (a : ℕ), 2^(n+1) ≤ a → a < 3*2^(n+1) → y q a = true →
        (∀ c < 2^(n+1), y q c = true ∧ y q (c+3*2^(n+1)) = true) ∨
        (∀ b < 2^(n+3), y q b = (decide (b < 2^n) ||
          (decide (3*2^n ≤ b) && decide (b < 5*2^n)) || decide (7*2^n ≤ b))))
    (hj : 1 ≤ j) (p : ℤ)
    (hc : x p (2^(j+1)-1) = true) :
    ∀ a < 2^(j+1), x p a = true := by
  have e : (2:ℕ)^(j+1) = 2*2^j := by ring
  have g : 0 < 2^j := by positivity
  have corner : cycle_power_dyadic_outer_projection (j+3) (j+1) (x p) (2^(j+1)-1) = true := by
    simpa only [cycle_power_dyadic_outer_projection,if_pos (show 2^(j+1)-1<2^(j+1) by omega)] using hc
  have f := cycle_power_dyadic_outer_projection_middle_full j x htight hexact hcover ih hj p
    (2^(j+1)-1) (by omega) (by omega) corner
  apply cycle_power_dyadic_corners_imp_initial_segment (j+3) x htight hexact hcover p (j+1) (by omega)
  intro i hi hi'
  by_cases he : i=j+1
  · rwa [he]
  have le : 2^i ≤ 2^j := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (f (2^i-1) (by omega)).1
