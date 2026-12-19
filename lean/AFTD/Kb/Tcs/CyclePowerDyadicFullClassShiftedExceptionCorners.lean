import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassShiftedFourCovers
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicCornerDescendsAlone
import AFTD.Kb.Tcs.CyclePowerDyadicCornersOfCornerPair

/-!
# cycle_power_dyadic_full_class_shifted_exception_corners

Topic: combinatorics   Node: caf7458131a2

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the first shifted vertex next to a full class in cycle_power_dyadic_full_class_right_no_inner_offset. Uses exact dyadic ownership and ordinary coverage without any vertex count.

In a tight, exactly and fully covered dyadic model let G = 2^j ≥ 2 and suppose the class at p is full, the class at p+2G contains p+4G and the class at p+r contains p+4G+1 with 2 ≤ r ≤ G. Then the class at p+4G+1 contains all offsets 2^l−1 for 1 ≤ l ≤ j+2.
-/

theorem cycle_power_dyadic_full_class_shifted_exception_corners (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (hfull : ∀ b < 2^(j+3), x p b = true) (hq : x (p + ((2*G:ℕ):ℤ)) (2*G) = true) 
    (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ G)
    (ht : x (p + (r:ℤ)) (4*G+1-r) = true) :
    ∀ l, 1 ≤ l → l ≤ j+2 → x (p + ((4*G+1:ℕ):ℤ)) (2^l-1) = true := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  obtain ⟨a,b,c⟩ := cycle_power_dyadic_full_class_shifted_four_covers j x htight hexact
    hcover p G hG hg hfull hq r hr hr' ht
  intro l hl hl'
  by_cases h : l = j+2
  · rwa [h,eH]
  by_cases h' : l = j+1
  · rwa [h',eQ]
  let V := p + ((4*G+1:ℕ):ℤ)
  have hp := cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega) (by omega)
    (x V) (htight _) (3*G-1) (by omega)
  have hy := hp.2 (by change 2^(j+1) ≤ _; omega) b
  obtain ⟨k,hk⟩ : ∃ k : ℕ, j = k+1 := ⟨j-1,by omega⟩
  have ek : G = 2*2^k := by rw [hG,hk]; ring
  have hA : x V (4*2^k-1) = true := by rw [show 4*2^k-1=2*G-1 by omega]; exact a
  have hB : x V (2^(j+3)-2*2^k-1) = true := by
    rw [show 2^(j+3)-2*2^k-1=3*G-1+2^(j+3)-2^(j+2) by omega]
    exact hy
  by_cases he : l = k+1
  · rw [he,show 2^(k+1)-1=2*2^k-1 by rw [pow_succ']]
    exact (cycle_power_dyadic_corner_descends_alone (j+3) k (by omega) x htight hexact
      hcover V hA hB).2.1
  exact (cycle_power_dyadic_corners_of_corner_pair (j+3) x htight hexact hcover V k
    (by omega) hA hB l (by omega)).1
