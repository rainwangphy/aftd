import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassRightNearHalfNoTopLow
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTopLowHalfClassNoLastLow
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTopLowEndgame

/-!
# cycle_power_dyadic_full_class_right_no_half_vertex_of_low_corners

Topic: combinatorics   Node: 2a34e614cbdd

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-12); no claim about the open problem itself.

Let G = 2^j, H = 4G, D = 8G = 2^(j+3), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < j+3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Suppose the class rooted at p is full: it contains every offset b < D. Suppose also that the class rooted at p + H contains the offsets 2^l - 1 for 1 <= l <= j+1 (its low corners 1, 3, ..., H/2 - 1). Then for 1 <= r < H/2 the class rooted at p + r does not contain the offset H - r, that is, the vertex p + H.
-/

theorem cycle_power_dyadic_full_class_right_no_half_vertex_of_low_corners (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true)
    (h3 : ∀ l, 1 ≤ l → l ≤ j+1 → x (p + ((2^(j+2) : ℕ) : ℤ)) (2^l - 1) = true) :
    ∀ r : ℕ, 1 ≤ r → r < 2^(j+1) → x (p + (r : ℤ)) (2^(j+2) - r) = false := by
  intro r hr1 hr
  by_cases c : 2^j < r
  · have h := cycle_power_dyadic_full_class_right_near_half_no_top_low j x htight hexact hcover p hfull
      r 0 hr (by omega)
    simpa using h
  · by_contra hne
    have hT : x (p + (r : ℤ)) (2^(j+2) - r) = true := by
      cases h : x (p + (r : ℤ)) (2^(j+2) - r)
      · exact absurd h hne
      · rfl
    have h2 := cycle_power_dyadic_full_class_top_low_half_class_no_last_low j x htight hexact hcover
      p hfull r hr1 (by omega) hT
    exact cycle_power_dyadic_full_class_top_low_endgame j x htight hexact hcover p hfull r hr1 hr hT h2 h3
