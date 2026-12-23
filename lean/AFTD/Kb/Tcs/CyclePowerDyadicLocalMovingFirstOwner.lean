import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassMovingCoverConclusion

/-!
# cycle_power_dyadic_local_moving_first_owner

Topic: combinatorics   Node: c54ee63b27d2

Provenance: helper lemma. OP-205, RT-1, IN-2589 (arXiv:2610.15635). Local consequences of exact ownership and ordinary coverage in the dyadic integer class model. The projection hypothesis, where used, is the proposed dichotomy one exponent lower.

Consider tight integer class models of width 8G, G = 2^j, with exact dyadic ownership and all ordinary pairs covered. Write coordinates relative to p. Assume at width 4G, when j ≥ 2, that every class meeting the middle half has both full outer quarters or is the union of the outer eighths and central quarter. Let 2 ≤ r ≤ G and let the class at c with 0 < c ≤ 2G contain vertex 4G. Suppose r contains 4G+1 and the top pair at 2G+r has no owner in [1,r]. Then some root u in (2G+r,4G+1] contains vertices 4G+1, 4G+r and 8G+r.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_local_moving_first_owner (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (no : ∀ s v : ℕ, 0 < s → s ≤ v → v = 2*G+r → s ≤ r →
      x (p+(s:ℤ)) (v-s) = true → x (p+(s:ℤ)) (v+4*G-s) = true → False)
    (C4 : x (p+(c:ℤ)) (4*G-c) = true)
    (ih : ∀ n : ℕ, 1 ≤ n → n+1=j → ∀ y : ℤ → ℕ → Bool,
      (∀ p, cycle_power_dyadic_class_weight (n+3) (y p) =
        (Finset.range (2^(n+3))).sum (fun a => (y p a).toNat)) →
      (∀ l < n+3, ∀ v : ℤ, (Finset.range (2^l)).sum (fun a =>
        (y (v-(a : ℤ)) a && y (v-(a : ℤ)) (a+2^(n+3)-2^l)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(n+3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(n+3)-d ∧ y (v-(a : ℤ)) a = true ∧ y (v-(a : ℤ)) (a+d) = true) →
      ∀ (q : ℤ) (a : ℕ), 2^(n+1) ≤ a → a < 3*2^(n+1) → y q a = true →
        (∀ c < 2^(n+1), y q c = true ∧ y q (c+3*2^(n+1)) = true) ∨
        (∀ b < 2^(n+3), y q b = (decide (b < 2^n) ||
          (decide (3*2^n ≤ b) && decide (b < 5*2^n)) || decide (7*2^n ≤ b))))
    (T4 : x (p+(r:ℤ)) (4*G+1-r) = true) :
    let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
    ∃ u, 2*G+r < u ∧ u ≤ 4*G+1 ∧ X u (4*G+1) ∧ X u (4*G+r) ∧ X u (8*G+r) := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
  obtain ⟨cov,last,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  obtain ⟨lG,hL,oG⟩ := sc G (by omega)
  have C8 := hH c (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) C4
  obtain ⟨u,hu,hu',u4,u8⟩ := cov (4*G+1) (8*G+r) (by omega) (by omega) (by omega)
  have hu1 : 2*G+1 < u := by
    by_contra! h
    have U := hH u (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) u4
    have T := hH r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) T4
    have := oH u r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega)
      (by omega) u4 U T4 T
    omega
  have hu2 : 2*G+r < u := by
    by_contra! h
    have U := lQ u (2*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega) u8
    have left := (cycle_power_dyadic_full_class_projected_anchor j x htight hexact hcover p ih
      G hG hg u (4*G+1) (by omega) (by omega) u4).2
    obtain ⟨s,hs,hs',s2,s8⟩ := cov (2*G+r) (8*G) (by omega) (by omega) (by omega)
    by_cases k : s ≤ r
    · have w := hH s (2*G+r) (2*G+r+4*G) (by omega) (by omega) (by omega) (by omega) s2
      exact no s (2*G+r) (by omega) hs rfl k s2 w
    by_cases k' : s ≤ G+r
    · have w := hQ s (2*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega) s2
      have := oQ s u (2*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega)
        (by omega) s2 w U u8
      omega
    by_cases k'' : s ≤ 2*G
    · exact left s (2*G+r) (by omega) (by omega) (by omega) s2
    have w := lH s (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) s8
    have := oH s c (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) (by omega) w s8 C4 C8
    omega
  have w := lH u (4*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega) u8
  exact ⟨u,hu2,hu,u4,w,u8⟩
