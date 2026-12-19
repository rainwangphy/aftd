import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.CyclePowerDyadicCornerStep
import AFTD.Kb.Tcs.CyclePowerDyadicCornerDescendsTwoLevels
import AFTD.Kb.Tcs.CyclePowerDyadicCornersOfCornerPair

/-!
# cycle_power_dyadic_far_class_low_corners_of_first_block

Topic: combinatorics   Node: 9de02689996c

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the shifted power case of cycle_power_dyadic_full_class_right_no_inner_offset. Adapts cycle_power_dyadic_full_class_top_low_far_class_low_corners.

Write G = 2^j, Q = 2G, H = 4G and D = 8G. In a tight integer Boolean class model with exact dyadic ownership and ordinary coverage, suppose 1 ≤ r ≤ G and the class at p+r contains p+H. If the class at p+Q contains every offset below Q, the class at p+H contains offsets 2^l−1 for all 1 ≤ l ≤ j+1.
-/

theorem cycle_power_dyadic_far_class_low_corners_of_first_block (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 2^j)
    (hbl : ∀ a < 2^(j+1), x (p + ((2^(j+1) : ℕ) : ℤ)) a = true)
    (hT : x (p + (r : ℤ)) (2^(j+2) - r) = true) :
    ∀ l, 1 ≤ l → l ≤ j+1 → x (p + ((2^(j+2) : ℕ) : ℤ)) (2^l - 1) = true := by
  intro l hl1 hl2
  have ej : (2:ℕ)^(j+1) = 2*2^j := by ring
  have hj0 : 0 < 2^j := by positivity
  have hh : (2:ℕ)^(j+2) = 2*2^(j+1) := by ring
  have N (l : ℕ) (hl : l ≤ j+1) := hbl (2^l-1)
    (by have := Nat.pow_le_pow_right (by norm_num : 0 < (2:ℕ)) hl; have h : 0 < 2^l := (by positivity); omega)
  have hpar := cycle_power_dyadic_tight_class_parent (j+3) (j+1+1) (by omega) (by omega)
    (x (p + (r : ℤ))) (htight _) (2^(j+2)-r) (by omega)
  simp only [Nat.add_sub_cancel] at hpar
  have htc := cycle_power_dyadic_corner_step j x htight hexact hcover p (j+1) le_rfl N
    (p + (r : ℤ)) (2^(j+2) - r) (by omega) (by omega) hT (hpar.2 (by omega) hT) (by omega)
  rcases Nat.lt_or_ge l (j+1) with hlt | hge
  swap
  · obtain rfl : l = j+1 := by omega
    exact htc.2
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hE0 : 0 < 2^k := by positivity
  have e1 : (2:ℕ)^(k+1) = 2*2^k := by ring
  have e2 : (2:ℕ)^(k+1+1) = 4*2^k := by ring
  have e2' : (2:ℕ)^(k+2) = 4*2^k := by ring
  have e3 : (2:ℕ)^(k+1+2) = 8*2^k := by ring
  have e4 : (2:ℕ)^(k+1+3) = 16*2^k := by ring
  have hS1 := hbl (3*2^k - 1) (by omega)
  have hS2 := hbl (4*2^k - 1) (by omega)
  have hSeq : p + ((2^(k+1+2) : ℕ) : ℤ) - ((4*2^k : ℕ) : ℤ) = p + ((2^(k+1+1) : ℕ) : ℤ) := by
    rw [e3, e2]; push_cast; ring
  have hpT := cycle_power_dyadic_tight_class_parent (k+1+3) (k+1+2) (by omega) (by omega)
    (x (p + (r : ℤ))) (htight (p + (r : ℤ))) (2^(k+1+2) - r) (by omega)
  have e7 : (2:ℕ)^(k+1+2-1) = 4*2^k := by
    rw [show k+1+2-1 = k+2 by omega]; ring
  have hTD := hpT.2 (by rw [e7]; omega) hT
  have tl := cycle_power_dyadic_corner_descends_two_levels (k+1+3) k (by omega) x htight
    hexact hcover (p + ((2^(k+1+2) : ℕ) : ℤ))
    (by rw [show 2^(k+1+3) - 4*2^k - 1 = 2^(k+1+3) - 2^(k+1+1) - 1 by omega]; exact htc.1)
    (by rw [hSeq]; exact hS1) (by rw [hSeq]; exact hS2)
    (p + (r : ℤ)) (2^(k+1+2) - r) (by omega)
    (by have hle : r ≤ 2^(k+1+2) := by omega
        push_cast [Nat.cast_sub hle]; ring)
    hT (by rwa [show 2^(k+1+2) - r + 2^(k+1+3) - 8*2^k = 2^(k+1+2) - r + 2^(k+1+3) - 2^(k+1+2) by omega])
    (by right; omega)
  rcases Nat.lt_or_ge l k with hlk | hlk
  · obtain ⟨n, hn⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have ek : (2:ℕ)^k = 2*2^n := by rw [hn]; ring
    have hA : x (p + ((2^(k+1+2) : ℕ) : ℤ)) (4*2^n - 1) = true := by
      rw [show 4*2^n - 1 = 2*2^k - 1 by omega]; exact tl.2.1
    have hpH := cycle_power_dyadic_tight_class_parent (k+1+3) (k+2) (by omega) (by omega)
      (x (p + ((2^(k+1+2) : ℕ) : ℤ))) (htight _) (3*2^k - 1) (by omega)
    have e8 : (2:ℕ)^(k+2-1) = 2*2^k := by
      rw [show k+2-1 = k+1 by omega]; ring
    have hB0 := hpH.2 (by rw [e8]; omega) tl.2.2
    have hB : x (p + ((2^(k+1+2) : ℕ) : ℤ)) (2^(k+1+3) - 2*2^n - 1) = true := by
      rwa [show 3*2^k - 1 + 2^(k+1+3) - 2^(k+2) = 2^(k+1+3) - 2*2^n - 1 by omega] at hB0
    exact (cycle_power_dyadic_corners_of_corner_pair (k+1+3) x htight hexact hcover
      (p + ((2^(k+1+2) : ℕ) : ℤ)) n (by omega) hA hB l (by omega)).1
  rcases Nat.lt_or_ge k l with hkl | hkl
  · obtain rfl : l = k + 1 := by omega
    rw [show 2^(k+1) - 1 = 2*2^k - 1 by omega]; exact tl.2.1
  · obtain rfl : l = k := by omega
    exact tl.1
