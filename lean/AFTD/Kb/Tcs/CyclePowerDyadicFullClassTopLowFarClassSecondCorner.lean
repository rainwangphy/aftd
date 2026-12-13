import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.CyclePowerDyadicCornerDescendsWithinClass
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTopLowDyadicChainBlocks
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTopLowFarClassTopCorner

/-!
# cycle_power_dyadic_full_class_top_low_far_class_second_corner

Topic: combinatorics   Node: 76158501616e

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-13); no claim about the open problem itself.

Let D = 2^(j+3) and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < j+3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Write G = 2^j, H = 4G and suppose the class rooted at p is full: it contains every offset b < D. Let 1 <= r < G and suppose the class rooted at p + r contains the offset H - r (the vertex p + H). Then the class rooted at p + H contains the offset G - 1. (This is the case l = j of cycle_power_dyadic_full_class_top_low_far_class_low_corners for r < G.)
-/

theorem cycle_power_dyadic_full_class_top_low_far_class_second_corner (j : ℕ)
    (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r < 2^j)
    (hT : x (p + (r : ℤ)) (2^(j+2) - r) = true) :
    x (p + ((2^(j+2) : ℕ) : ℤ)) (2^j - 1) = true := by
  have e1 : (2:ℕ)^(j+1) = 2*2^j := by ring
  have e2 : (2:ℕ)^(j+2) = 4*2^j := by ring
  have e3 : (2:ℕ)^(j+3) = 8*2^j := by ring
  have hE0 : 0 < 2^j := by positivity
  have htc := (cycle_power_dyadic_full_class_top_low_far_class_top_corner j x htight hexact hcover
    p hfull r hr1 (by omega) hT).1
  have hbl := cycle_power_dyadic_full_class_top_low_dyadic_chain_blocks j x htight hexact hcover
    p hfull r hr1 (by omega) hT (j+1) le_rfl
  have hpT := cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega) (by omega)
    (x (p + (r : ℤ))) (htight (p + (r : ℤ))) (2^(j+2) - r) (by omega)
  have e7 : (2:ℕ)^(j+2-1) = 2*2^j := by
    rw [show j+2-1 = j+1 by omega]; ring
  have hTD := hpT.2 (by rw [e7]; omega) hT
  have hSeq : p + ((2^(j+2) : ℕ) : ℤ) - ((2^(j+1) : ℕ) : ℤ) = p + ((2^(j+1) : ℕ) : ℤ) := by
    rw [e2, e1]; push_cast; ring
  refine cycle_power_dyadic_corner_descends_within_class (j+3) j (by omega) x htight hexact hcover
    (p + ((2^(j+2) : ℕ) : ℤ)) htc ?_ ?_ (p + (r : ℤ)) (2^(j+2) - r) (by omega) ?_ hT hTD ?_
  · rw [hSeq]
    exact (hbl (2^(j+1) - 1) (by omega)).1
  · rw [hSeq]
    have := (hbl (2^j) (by omega)).2
    rwa [show 2^(j+3) - 1 - 2^j = 2^(j+3) - 2^j - 1 by omega] at this
  · have hle : r ≤ 2^(j+2) := by omega
    push_cast [Nat.cast_sub hle]
    ring
  · right; omega
