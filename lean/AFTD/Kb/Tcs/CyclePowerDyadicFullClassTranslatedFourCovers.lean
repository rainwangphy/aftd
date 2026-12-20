import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTranslatedQuarterPair
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_full_class_translated_four_covers

Topic: combinatorics   Node: 69b32a085759

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper toward cycle_power_dyadic_full_class_right_no_inner_offset in the count-free integer model.

Write G = 2^j, Q = 2G, H = 4G and D = 8G. In a tight integer Boolean class model with exact dyadic ownership and ordinary pair coverage, let G ≥ 2 and suppose p−q is full with 0 ≤ q < G. Suppose p+c contains p+H for G < c ≤ Q, and p+r contains p+H+1 for 2 ≤ r ≤ G. Then p+H+1 contains offsets Q−1, 3G−1 and H−1.
-/

theorem cycle_power_dyadic_full_class_translated_four_covers (j : ℕ) (x : ℤ → ℕ → Bool)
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
    let R := p + ((4*G+1:ℕ):ℤ)
    x R (2*G-1) = true ∧ x R (3*G-1) = true ∧ x R (4*G-1) = true := by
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
  have Q8 := hH c (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) Q4
  have no (s v : ℕ) (hs : 0 < s) (hsv : s ≤ v) (hv : v ≤ 2*G)
      (u : X s v) (w : X s (v+4*G)) : False := by
    have := rt1h_own (j+3) x hexact (j+2) (by omega) (p+(s:ℤ)) (p-(q:ℤ))
      (v-s) (v+4*G-s) (v+q) (v+4*G+q) (by omega) (by omega) (by omega) (by omega)
      (by omega) u w (hfull _ (by omega)) (hfull _ (by omega))
    omega
  have T9 := hH r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) ht
  -- The cover of (4G+1,9G) owns (5G,9G).
  obtain ⟨u,hu,hu',u4,u9⟩ := cov (4*G+1) (9*G) (by omega) (by omega) (by omega)
  have ub : 3*G < u := by
    by_contra! h
    by_cases h' : u ≤ 2*G+1
    · have w := hH u (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) u4
      have := oH u r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) (by omega) u4 w ht T9
      omega
    have w := lQ u (3*G) (9*G) (by omega) (by omega) (by omega) (by omega) u9
    have := oQ u c (3*G) (9*G) (by omega) (by omega) (by omega) (by omega) (by omega) w u9 Q3 Q9
    omega
  have u5 := lH u (5*G) (9*G) (by omega) (by omega) (by omega) (by omega) u9
  -- The cover of (6G,8G) owns (8G,12G).
  obtain ⟨s,hs,hs',s6,s8⟩ := cov (6*G) (8*G) (by omega) (by omega) (by omega)
  have sb : 4*G < s := by
    by_contra! h
    by_cases h' : s ≤ 2*G
    · have w := lH s (2*G) (6*G) (by omega) (by omega) (by omega) (by omega) s6
      exfalso
      exact no s (2*G) (by omega) (by omega) (by omega) w
        (by rw [show (2*G)+4*G=6*G by omega]; exact s6)
    have w := lH s (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) s8
    have := oH s c (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) (by omega) w s8 Q4 Q8
    omega
  have s12 := hH s (8*G) (12*G) (by omega) (by omega) (by omega) (by omega) s8
  -- The cover of (5G,8G) has the same root.
  obtain ⟨b,hb,hb',b5,b8⟩ := cov (5*G) (8*G) (by omega) (by omega) (by omega)
  have be : b = s := by
    by_cases h : b ≤ G
    · have w := lH b G (5*G) (by omega) (by omega) (by omega) (by omega) b5
      exfalso
      exact no b G (by omega) (by omega) (by omega) w
        (by rw [show G+4*G=5*G by omega]; exact b5)
    by_cases h' : b ≤ 2*G
    · have w := hH b (5*G) (9*G) (by omega) (by omega) (by omega) (by omega) b5
      have := oH b u (5*G) (9*G) (by omega) (by omega) (by omega) (by omega) (by omega) b5 w u5 u9
      omega
    by_cases h'' : b ≤ 4*G
    · have w := lH b (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) b8
      have := oH b c (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) (by omega) w b8 Q4 Q8
      omega
    have w := hH b (8*G) (12*G) (by omega) (by omega) (by omega) (by omega) b8
    exact oH b s (8*G) (12*G) (by omega) (by omega) (by omega) (by omega) (by omega) b8 w s8 s12
  subst b
  -- The cover of (7G,12G) must agree at one of the three scales.
  obtain ⟨d,hd,hd',d7,d12⟩ := cov (7*G) (12*G) (by omega) (by omega) (by omega)
  have de : d = s := by
    by_cases h : 6*G < d
    · have w := lH d (8*G) (12*G) (by omega) (by omega) (by omega) (by omega) d12
      exact oH d s (8*G) (12*G) (by omega) (by omega) (by omega) (by omega) (by omega) w d12 s8 s12
    by_cases h' : 5*G < d
    · have w := lQ d (6*G) (12*G) (by omega) (by omega) (by omega) (by omega) d12
      exact oQ d s (6*G) (12*G) (by omega) (by omega) (by omega) (by omega) (by omega) w d12 s6 s12
    have w := hH d (7*G) (11*G) (by omega) (by omega) (by omega) (by omega) d7
    have y := lQ d (5*G) (11*G) (by omega) (by omega) (by omega) (by omega) w
    exact oG d s (5*G) (12*G) (by omega) (by omega) (by omega) (by omega) (by omega) y d12 b5 s12
  subst d
  have s11 := hH s (7*G) (11*G) (by omega) (by omega) (by omega) (by omega) d7
  have eu : u = 4*G+1 := by
    by_contra! h
    have w := hQ u (5*G) (11*G) (by omega) (by omega) (by omega) (by omega) u5
    have := oQ u s (5*G) (11*G) (by omega) (by omega) (by omega) (by omega) (by omega) u5 w b5 s11
    omega
  have u12 := last u
  rw [show u+8*G-1=12*G by omega] at u12
  have us := oG u s (5*G) (12*G) (by omega) (by omega) (by omega) (by omega) (by omega) u5 u12 b5 s12
  have se : s = 4*G+1 := by omega
  rw [se] at s6 d7 s8
  dsimp only
  rw [show 2*G-1=6*G-(4*G+1) by omega,show 3*G-1=7*G-(4*G+1) by omega,
    show 4*G-1=8*G-(4*G+1) by omega]
  exact ⟨s6,d7,s8⟩
