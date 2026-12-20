import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_full_class_translated_quarter_pair

Topic: combinatorics   Node: caea7ce91814

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper toward cycle_power_dyadic_full_class_right_no_inner_offset in the count-free integer model.

Write G = 2^j, Q = 2G, H = 4G and D = 8G. In a tight integer Boolean class model with exact dyadic ownership and ordinary pair coverage, let G ≥ 2 and suppose p−q is full with 0 ≤ q < G. If G < c ≤ Q and p+c contains p+H then it contains both p+3G and p+9G.
-/

theorem cycle_power_dyadic_full_class_translated_quarter_pair (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (Q4 : x (p+(c:ℤ)) (4*G-c) = true) :
    x (p+(c:ℤ)) (3*G-c) = true ∧ x (p+(c:ℤ)) (9*G-c) = true := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
  obtain ⟨cov,last,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  obtain ⟨lG,hL,oG⟩ := sc G (by omega)
  have Q8 := hH c (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) Q4
  have Q2 := lQ c (2*G) (8*G) (by omega) (by omega) (by omega) (by omega) Q8
  obtain ⟨s,hs,hs',u,v⟩ := cov (3*G) (8*G) (by omega) (by omega) (by omega)
  have he : s = c := by
    by_cases h : s ≤ G
    · have w := hH s (3*G) (7*G) (by omega) (by omega) (by omega) (by omega) u
      have := rt1h_own (j+3) x hexact (j+2) (by omega) (p+(s:ℤ)) (p-(q:ℤ))
        (3*G-s) (7*G-s) (3*G+q) (7*G+q) (by omega) (by omega) (by omega) (by omega)
        (by omega) u w (hfull _ (by omega)) (hfull _ (by omega))
      omega
    by_cases h' : 2*G < s
    · have w := lH s (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) v
      exact oH s c (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) (by omega)
        w v Q4 Q8
    have w := lQ s (2*G) (8*G) (by omega) (by omega) (by omega) (by omega) v
    exact oQ s c (2*G) (8*G) (by omega) (by omega) (by omega) (by omega) (by omega)
      w v Q2 Q8
  subst s
  exact ⟨u,hQ c (3*G) (9*G) (by omega) (by omega) (by omega) (by omega) u⟩
