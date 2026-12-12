import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTopLowDyadicChainCorners
import AFTD.Kb.Tcs.CyclePowerDyadicCornerStep

/-!
# cycle_power_dyadic_full_class_top_low_far_class_top_corner

Topic: combinatorics   Node: a02d2dff5f38

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-12); no claim about the open problem itself.

Let D = 2^(j+3) and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < j+3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Write H = D/2 and suppose the class rooted at p is full: it contains every offset b < D. Let 1 <= r < H/2 and suppose the class rooted at p + r contains the offset H - r (the vertex p + H). Then the class rooted at p + H contains the offsets D - H/2 - 1 and H/2 - 1. (This is the case l = j+1 of cycle_power_dyadic_full_class_top_low_far_class_low_corners.)
-/

theorem cycle_power_dyadic_full_class_top_low_far_class_top_corner (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r < 2^(j+1))
    (hT : x (p + (r : ℤ)) (2^(j+2) - r) = true) :
    x (p + ((2^(j+2) : ℕ) : ℤ)) (2^(j+3) - 2^(j+1) - 1) = true ∧
      x (p + ((2^(j+2) : ℕ) : ℤ)) (2^(j+1) - 1) = true := by
  have hN := cycle_power_dyadic_full_class_top_low_dyadic_chain_corners j x htight hexact hcover
    p hfull r hr1 hr hT (j+1) le_rfl
  have e : (2:ℕ)^(j+1+1) = 2*2^(j+1) := by ring
  have e2 : (2:ℕ)^(j+2) = 2*2^(j+1) := by ring
  have hpT := cycle_power_dyadic_tight_class_parent (j+3) (j+1+1) (by omega) (by omega)
    (x (p + (r : ℤ))) (htight (p + (r : ℤ))) (2^(j+2) - r) (by omega)
  simp only [Nat.add_sub_cancel] at hpT
  have hTD := hpT.2 (by omega) hT
  have h := cycle_power_dyadic_corner_step j x htight hexact hcover p (j+1) le_rfl hN
    (p + (r : ℤ)) (2^(j+2) - r) (by omega) (by omega) hT hTD (by omega)
  exact h
