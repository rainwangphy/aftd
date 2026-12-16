import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTopLowFarClassTopCorner
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTopLowDyadicChainBlocks
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicCornerDescendsTwoLevels
import AFTD.Kb.Tcs.CyclePowerDyadicCornersOfCornerPair

/-!
# cycle_power_dyadic_full_class_top_low_far_class_low_corners

Topic: combinatorics   Node: 75da3675f883

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Posed here (RT-1, 2026-12-12) as a special case of cycle_power_dyadic_inner_offset_outer_full_or_island; not a claim of the paper.

Conjecture. Let G = 2^j, H = 4G, D = 8G = 2^(j+3), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < j+3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Suppose the class rooted at p is full: it contains every offset b < D. Let 1 <= r <= G and suppose the class rooted at p + r contains the offset H - r (the vertex p + H). Then the class rooted at p + H contains the offsets 2^l - 1 for 1 <= l <= j+1. (The hypothesis is expected to be contradictory; this is the one fact still missing for that: with it, cycle_power_dyadic_full_class_top_low_endgame and cycle_power_dyadic_full_class_top_low_half_class_no_last_low give False.)
-/

theorem cycle_power_dyadic_full_class_top_low_far_class_low_corners (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 2^j)
    (hT : x (p + (r : ℤ)) (2^(j+2) - r) = true) :
    ∀ l, 1 ≤ l → l ≤ j+1 → x (p + ((2^(j+2) : ℕ) : ℤ)) (2^l - 1) = true := by
  intro l hl1 hl2
  have ej : (2:ℕ)^(j+1) = 2*2^j := by ring
  have hj0 : 0 < 2^j := by positivity
  have htc := cycle_power_dyadic_full_class_top_low_far_class_top_corner j x htight hexact
    hcover p hfull r hr1 (by omega) hT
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
  have hbl := cycle_power_dyadic_full_class_top_low_dyadic_chain_blocks (k+1) x htight hexact
    hcover p hfull r hr1 (by omega) hT (k+1+1) le_rfl
  have hS1 := (hbl (3*2^k - 1) (by omega)).1
  have hS2 := (hbl (4*2^k - 1) (by omega)).1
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
