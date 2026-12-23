import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules

/-!
# cycle_power_dyadic_local_moving_far_owner

Topic: combinatorics   Node: a35307a8bedc

Provenance: helper lemma. OP-205, RT-1, IN-2589 (arXiv:2610.15635). Local consequences of exact ownership and ordinary coverage in the dyadic integer class model. The projection hypothesis, where used, is the proposed dichotomy one exponent lower.

Consider tight integer class models of width 8G, G = 2^j, with exact dyadic ownership and all ordinary pairs covered. Write coordinates relative to p. Let 2 ≤ r ≤ G and let the class at c with 0 < c ≤ 2G contain vertex 4G. If the top pairs starting at r and 2G have no positive owner and a class rooted in (2G+r,4G+1] contains both 4G+r and 8G+r, some root in (4G,4G+r] contains 6G, 8G and 12G.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_local_moving_far_owner (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (c r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ G)
    (hc : 0 < c) (hc' : c ≤ 2*G)
    (no : ∀ s v : ℕ, 0 < s → s ≤ v → (v = r ∨ v = 2*G) →
      x (p+(s:ℤ)) (v-s) = true → x (p+(s:ℤ)) (v+4*G-s) = true → False)
    (C4 : x (p+(c:ℤ)) (4*G-c) = true)
    (u : ℕ) (hu : 2*G+r < u) (hu' : u ≤ 4*G+1)
    (U4 : x (p+(u:ℤ)) (4*G+r-u) = true)
    (U8 : x (p+(u:ℤ)) (8*G+r-u) = true) :
    let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
    ∃ s, 4*G < s ∧ s ≤ 4*G+r ∧ X s (6*G) ∧ X s (8*G) ∧ X s (12*G) := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
  obtain ⟨cov,last,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  obtain ⟨lG,hL,oG⟩ := sc G (by omega)
  have C8 := hH c (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) C4
  obtain ⟨s,hs,hs',s6,s8⟩ := cov (6*G) (8*G) (by omega) (by omega) (by omega)
  have sb : 4*G < s := by
    by_contra! h
    by_cases k : s ≤ 2*G
    · have w := lH s (2*G) (6*G) (by omega) (by omega) (by omega) (by omega) s6
      exact no s (2*G) (by omega) k (by omega) w
        (by rw [show 2*G+4*G=6*G by omega]; exact s6)
    have w := lH s (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) s8
    have := oH s c (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) (by omega) w s8 C4 C8
    omega
  have s12 := hH s (8*G) (12*G) (by omega) (by omega) (by omega) (by omega) s8
  obtain ⟨b,hb,hb',b4,b8⟩ := cov (4*G+r) (8*G) (by omega) (by omega) (by omega)
  have be : b=s := by
    by_cases k : b ≤ r
    · have w := lH b r (4*G+r) (by omega) (by omega) (by omega) (by omega) b4
      exfalso
      exact no b r (by omega) k (by omega) w (by rw [Nat.add_comm]; exact b4)
    by_cases k' : b ≤ 2*G
    · have w := hH b (4*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega) b4
      have := oH b u (4*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega) (by omega)
        b4 w U4 U8
      omega
    by_cases k'' : b ≤ 4*G
    · have w := lH b (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) b8
      have := oH b c (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) (by omega) w b8 C4 C8
      omega
    have w := hH b (8*G) (12*G) (by omega) (by omega) (by omega) (by omega) b8
    exact oH b s (8*G) (12*G) (by omega) (by omega) (by omega) (by omega) (by omega) b8 w s8 s12
  exact ⟨s,sb,by omega,s6,s8,s12⟩
