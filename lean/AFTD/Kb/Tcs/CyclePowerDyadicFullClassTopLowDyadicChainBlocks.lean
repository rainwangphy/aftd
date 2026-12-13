import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.CyclePowerDyadicCornersImpInitialSegment
import AFTD.Kb.Tcs.CyclePowerDyadicHighCornersImpFinalSegment
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTopLowDyadicChain
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTopLowDyadicChainCorners
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTopLowDyadicChainUpperHalf

/-!
# cycle_power_dyadic_full_class_top_low_dyadic_chain_blocks

Topic: combinatorics   Node: 951ea4cc40b9

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-13); no claim about the open problem itself.

Let D = 2^(j+3) and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < j+3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Write H = D/2 and suppose the class rooted at p is full: it contains every offset b < D. Let 1 <= r < H/2 and suppose the class rooted at p + r contains the offset H - r (the vertex p + H). Then for every i <= j+1 the class rooted at p + 2^i contains both outer blocks of length 2^i: every offset a and every offset D - 1 - a with a < 2^i.
-/

theorem cycle_power_dyadic_full_class_top_low_dyadic_chain_blocks (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r < 2^(j+1))
    (hT : x (p + (r : ℤ)) (2^(j+2) - r) = true) :
    ∀ i, i ≤ j+1 → ∀ a, a < 2^i → x (p + ((2^i : ℕ) : ℤ)) a = true ∧
      x (p + ((2^i : ℕ) : ℤ)) (2^(j+3) - 1 - a) = true := by
  intro i hi a ha
  have hch := cycle_power_dyadic_full_class_top_low_dyadic_chain j x htight hexact hcover p hfull
    r hr1 hr hT
  have hco := cycle_power_dyadic_full_class_top_low_dyadic_chain_corners j x htight hexact hcover
    p hfull r hr1 hr hT
  have hup := cycle_power_dyadic_full_class_top_low_dyadic_chain_upper_half j x htight hexact hcover
    p hfull r hr1 hr hT
  refine ⟨cycle_power_dyadic_corners_imp_initial_segment (j+3) x htight hexact hcover
    (p + ((2^i : ℕ) : ℤ)) i (by omega) (fun l _ hl => hco i hi l hl) a ha, ?_⟩
  refine cycle_power_dyadic_high_corners_imp_final_segment (j+3) x htight hexact hcover
    (p + ((2^i : ℕ) : ℤ)) i (by omega) ?_ a ha
  intro t ht1 hti
  by_cases hte : t = i
  · rw [hte]; exact (hch i hi).2
  obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
  have hI : (2:ℕ)^(k+1) = 2*2^k := by ring
  have htk : 2^t ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ht0 : 0 < 2^t := by positivity
  have hkj : 2^(k+1) ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e3 : (2:ℕ)^(j+3) = 4*2^(j+1) := by ring
  have hlow := hup k (by omega) (2^(k+1) - 2^t) (by omega) (by omega)
  have hpar := cycle_power_dyadic_tight_class_parent (j+3) (k+1) (by omega) (by omega)
    (x (p + ((2^(k+1) : ℕ) : ℤ))) (htight _) (2^(k+1) - 2^t) (by omega)
  simp only [Nat.add_sub_cancel] at hpar
  have := hpar.2 (by omega) hlow
  rwa [show 2^(k+1) - 2^t + 2^(j+3) - 2^(k+1) = 2^(j+3) - 2^t by omega] at this
