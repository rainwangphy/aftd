import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassQuarterOwnerBlocks
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassShiftedExceptionCorners
import AFTD.Kb.Tcs.CyclePowerDyadicCornersImpInitialSegment

/-!
# cycle_power_dyadic_full_class_shifted_exception_no_last_low

Topic: combinatorics   Node: fa23140b46c2

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the first shifted vertex next to a full class in cycle_power_dyadic_full_class_right_no_inner_offset. Uses exact dyadic ownership and ordinary coverage without any vertex count.

For G = 2^j ≥ 2 assume a tight, exactly and fully covered model with a full class at p. If the class at p+2G contains p+4G and the class at p+r contains p+4G+1 for 2 ≤ r ≤ G, then the class at p+2G+1 lacks offset 4G−1.
-/

theorem cycle_power_dyadic_full_class_shifted_exception_no_last_low (j : ℕ) (x : ℤ → ℕ → Bool)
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
    x (p + ((2*G+1:ℕ):ℤ)) (4*G-1) = false := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
  obtain ⟨cov,last,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  obtain ⟨lG,hL,oG⟩ := sc G (by omega)
  have qb := cycle_power_dyadic_full_class_quarter_owner_blocks j x htight hexact hcover p
    G hG hg hfull hq
  have cor := cycle_power_dyadic_full_class_shifted_exception_corners j x htight hexact hcover
    p G hG hg hfull hq r hr hr' ht
  have block := cycle_power_dyadic_corners_imp_initial_segment (j+3) x htight hexact hcover
    (p + ((4*G+1:ℕ):ℤ)) (j+2) (by omega) cor
  have V (v : ℕ) (h1 : 4*G+1 ≤ v) (h2 : v ≤ 8*G) : X (4*G+1) v :=
    block (v-(4*G+1)) (by omega)
  have Q3 : X (2*G) (3*G-1) := (qb (3*G-1-2*G) (by omega)).1
  have Q9 : X (2*G) (9*G-1) := by
    change x _ _ = _
    rw [show 9*G-1-2*G=6*G+(G-1) by omega]
    exact (qb (G-1) (by omega)).2
  have V5 := V (5*G-1) (by omega) (by omega)
  have V11 := hH (4*G+1) (7*G-1) (11*G-1) (by omega) (by omega) (by omega) (by omega) (V _ (by omega) (by omega))
  have V12 := hH (4*G+1) (8*G-1) (12*G-1) (by omega) (by omega) (by omega) (by omega) (V _ (by omega) (by omega))
  cases hs : x (p + ((2*G+1:ℕ):ℤ)) (4*G-1)
  · rfl
  exfalso
  have S6 : X (2*G+1) (6*G) := by
    change x _ _ = _
    rwa [show 6*G-(2*G+1)=4*G-1 by omega]
  have S10 := hH (2*G+1) (6*G) (10*G) (by omega) (by omega) (by omega) (by omega) S6
  obtain ⟨s,hs1,hs2,s5,s10⟩ := cov (5*G-1) (10*G) (by omega) (by omega) (by omega)
  by_cases h : s < 3*G
  · have w := hH s (5*G-1) (9*G-1) (by omega) (by omega) (by omega) (by omega) s5
    have y := lQ s (3*G-1) (9*G-1) (by omega) (by omega) (by omega) (by omega) w
    have := oQ s (2*G) (3*G-1) (9*G-1) (by omega) (by omega) (by omega) (by omega) (by omega) y w Q3 Q9
    omega
  by_cases h' : s < 4*G
  · have w := hQ s (5*G-1) (11*G-1) (by omega) (by omega) (by omega) (by omega) s5
    have := oQ s (4*G+1) (5*G-1) (11*G-1) (by omega) (by omega) (by omega) (by omega) (by omega) s5 w V5 V11
    omega
  by_cases he : s = 4*G
  · have w := last s
    rw [show s+8*G-1=12*G-1 by omega] at w
    have := oG s (4*G+1) (5*G-1) (12*G-1) (by omega) (by omega) (by omega) (by omega) (by omega) s5 w V5 V12
    omega
  have w := lH s (6*G) (10*G) (by omega) (by omega) (by omega) (by omega) s10
  have := oH s (2*G+1) (6*G) (10*G) (by omega) (by omega) (by omega) (by omega) (by omega) w s10 S6 S10
  omega
