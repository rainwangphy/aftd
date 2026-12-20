import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTranslatedQuarterPair
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTranslatedExceptionCorners
import AFTD.Kb.Tcs.CyclePowerDyadicCornersImpInitialSegment

/-!
# cycle_power_dyadic_full_class_translated_exception_no_last_low

Topic: combinatorics   Node: b2f25f9481ba

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper toward cycle_power_dyadic_full_class_right_no_inner_offset in the count-free integer model.

Write G = 2^j, Q = 2G, H = 4G and D = 8G. In a tight integer Boolean class model with exact dyadic ownership and ordinary pair coverage, let G ≥ 2 and suppose p−q is full with 0 ≤ q < G. Suppose p+c contains p+H for G < c ≤ Q, and p+r contains p+H+1 for 2 ≤ r ≤ G. Then p+Q+1 lacks offset H−1.
-/

theorem cycle_power_dyadic_full_class_translated_exception_no_last_low (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (q c : ℕ) (hq : q < G) (hc : G < c) (hc' : c ≤ 2*G)
    (hfull : ∀ b < 2^(j+3), x (p-(q:ℤ)) b = true)
    (Q4 : x (p+(c:ℤ)) (4*G-c) = true)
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
  obtain ⟨Q3,Q9⟩ := cycle_power_dyadic_full_class_translated_quarter_pair j x htight hexact
    hcover p G hG hg q c hq hc hc' hfull Q4
  have cor := cycle_power_dyadic_full_class_translated_exception_corners j x htight hexact hcover
    p G hG hg q c hq hc hc' hfull Q4 r hr hr' ht
  have block := cycle_power_dyadic_corners_imp_initial_segment (j+3) x htight hexact hcover
    (p + ((4*G+1:ℕ):ℤ)) (j+2) (by omega) cor
  have V (v : ℕ) (h1 : 4*G+1 ≤ v) (h2 : v ≤ 8*G) : X (4*G+1) v :=
    block (v-(4*G+1)) (by omega)
  have V5 := V (5*G) (by omega) (by omega)
  have V11 := hH (4*G+1) (7*G) (11*G) (by omega) (by omega) (by omega) (by omega) (V _ (by omega) (by omega))
  cases hs : x (p + ((2*G+1:ℕ):ℤ)) (4*G-1)
  · rfl
  exfalso
  have S6 : X (2*G+1) (6*G) := by
    change x _ _ = _
    rwa [show 6*G-(2*G+1)=4*G-1 by omega]
  have S10 := hH (2*G+1) (6*G) (10*G) (by omega) (by omega) (by omega) (by omega) S6
  obtain ⟨s,hs1,hs2,s5,s10⟩ := cov (5*G) (10*G) (by omega) (by omega) (by omega)
  by_cases h : s ≤ 3*G
  · have w := hH s (5*G) (9*G) (by omega) (by omega) (by omega) (by omega) s5
    have y := lQ s (3*G) (9*G) (by omega) (by omega) (by omega) (by omega) w
    have := oQ s c (3*G) (9*G) (by omega) (by omega) (by omega) (by omega) (by omega) y w Q3 Q9
    omega
  by_cases h' : s ≤ 4*G
  · have w := hQ s (5*G) (11*G) (by omega) (by omega) (by omega) (by omega) s5
    have := oQ s (4*G+1) (5*G) (11*G) (by omega) (by omega) (by omega) (by omega) (by omega) s5 w V5 V11
    omega
  have w := lH s (6*G) (10*G) (by omega) (by omega) (by omega) (by omega) s10
  have := oH s (2*G+1) (6*G) (10*G) (by omega) (by omega) (by omega) (by omega) (by omega) w s10 S6 S10
  omega
