import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassRightNearHalfNoTopLow

/-!
# cycle_power_dyadic_full_class_right_no_second_quarter_offset

Topic: combinatorics   Node: 35c33fb7ae08

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-12); no claim about the open problem itself.

Let G = 2^j, D = 8G = 2^(j+3), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < j+3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Suppose the class rooted at p is full: it contains every offset b < D. Then for 1 <= r < 2G the class rooted at p + r contains no offset a with 2G <= a < 3G (the second quarter [D/4, 3D/8) of the offsets).
-/

theorem cycle_power_dyadic_full_class_right_no_second_quarter_offset (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true)
    (r a : ℕ) (hr1 : 1 ≤ r) (hr : r < 2^(j+1)) (ha1 : 2*2^j ≤ a) (ha2 : a < 3*2^j) :
    x (p + (r : ℤ)) a = false := by
  have e1 : (2:ℕ)^(j+1) = 2*2^j := by ring
  have e2 : (2:ℕ)^(j+2) = 4*2^j := by ring
  have e3 : (2:ℕ)^(j+3) = 8*2^j := by ring
  have hG0 : 0 < 2^j := by positivity
  have e21 : (2:ℕ)^(j+2-1) = 2*2^j := by
    rw [show j+2-1 = j+1 by omega]; ring
  by_cases c : a + r < 4*2^j
  · have hp2 := cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega) (by omega)
      (x (p + (r : ℤ))) (htight (p + (r : ℤ))) a (by omega)
    by_contra hne
    have hx : x (p + (r : ℤ)) a = true := by
      cases h : x (p + (r : ℤ)) a
      · exact absurd h hne
      · rfl
    have u := hp2.2 (by omega) hx
    have := rt1h_own (j+3) x hexact (j+2) (by omega) (p + (r : ℤ)) p a (a + 2^(j+3) - 2^(j+2))
      (a + r) (a + r + 2^(j+3) - 2^(j+2))
      (by omega) (by omega) rfl rfl (by push_cast; omega) hx u
      (hfull (a + r) (by omega)) (hfull (a + r + 2^(j+3) - 2^(j+2)) (by omega))
    omega
  · have h := cycle_power_dyadic_full_class_right_near_half_no_top_low j x htight hexact hcover p hfull
      r (a + r - 4*2^j) hr (by omega)
    rwa [show 2^(j+2) - r + (a + r - 4*2^j) = a by omega] at h
