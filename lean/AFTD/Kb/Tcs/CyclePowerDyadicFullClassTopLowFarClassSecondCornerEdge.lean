import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.CyclePowerDyadicCornerDescendsWithinClassFarOwner
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTopLowDyadicChainBlocks
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTopLowFarClassTopCorner

/-!
# cycle_power_dyadic_full_class_top_low_far_class_second_corner_edge

Topic: combinatorics   Node: ca618c81665c

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-14); no claim about the open problem itself.

Let D = 2^(j+3) and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < j+3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Write G = 2^j, H = 4G and suppose the class rooted at p is full: it contains every offset b < D. Suppose the class rooted at p + G contains the offset H - G = 3G (the vertex p + H). Then the class rooted at p + H contains the offset G - 1. (This is the case l = j, r = G of cycle_power_dyadic_full_class_top_low_far_class_low_corners, which cycle_power_dyadic_full_class_top_low_far_class_second_corner leaves out.)
-/

theorem cycle_power_dyadic_full_class_top_low_far_class_second_corner_edge (j : ℕ)
    (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true)
    (hT : x (p + ((2^j : ℕ) : ℤ)) (2^(j+2) - 2^j) = true) :
    x (p + ((2^(j+2) : ℕ) : ℤ)) (2^j - 1) = true := by
  rcases j with _ | k
  · have hh := hexact 0 (by omega) (p + ((2^(0+2) : ℕ) : ℤ))
    simp at hh
    simpa using hh.1
  have hE0 : 0 < 2^k := by positivity
  have e1 : (2:ℕ)^(k+1) = 2*2^k := by ring
  have e2 : (2:ℕ)^(k+1+1) = 4*2^k := by ring
  have e3 : (2:ℕ)^(k+1+2) = 8*2^k := by ring
  have e4 : (2:ℕ)^(k+1+3) = 16*2^k := by ring
  have htc := (cycle_power_dyadic_full_class_top_low_far_class_top_corner (k+1) x htight hexact
    hcover p hfull (2^(k+1)) (by omega) (by omega) hT).1
  have hbl := cycle_power_dyadic_full_class_top_low_dyadic_chain_blocks (k+1) x htight hexact
    hcover p hfull (2^(k+1)) (by omega) (by omega) hT (k+1+1) le_rfl
  have hS1 := (hbl (3*2^k - 1) (by omega)).1
  have hS2 := (hbl (4*2^k - 1) (by omega)).1
  have hSeq : p + ((2^(k+1+2) : ℕ) : ℤ) - ((4*2^k : ℕ) : ℤ) = p + ((2^(k+1+1) : ℕ) : ℤ) := by
    rw [e3, e2]; push_cast; ring
  have hWeq : p + ((2^(k+1+2) : ℕ) : ℤ) - ((6*2^k : ℕ) : ℤ) = p + ((2^(k+1) : ℕ) : ℤ) := by
    rw [e3, e1]; push_cast; ring
  have := cycle_power_dyadic_corner_descends_within_class_far_owner (k+1+3) k (by omega) x htight
    hexact hcover (p + ((2^(k+1+2) : ℕ) : ℤ))
    (by rwa [show 2^(k+1+3) - 4*2^k - 1 = 2^(k+1+3) - 2^(k+1+1) - 1 by omega])
    (by rw [hSeq]; exact hS1) (by rw [hSeq]; exact hS2)
    (by rw [hWeq]; rwa [show 6*2^k = 2^(k+1+2) - 2^(k+1) by omega])
  rwa [show 2^(k+1) - 1 = 2*2^k - 1 by omega]
