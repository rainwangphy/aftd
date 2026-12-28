import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassMovingCoverConclusion
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetAdjacentSwitch

/-!
# cycle_power_dyadic_inner_offset_moving_owner

Topic: combinatorics   Node: a4c9f5b5888c

Provenance: helper lemma. OP-205, RT-1, IN-2899 (arXiv:2610.15635). Helper for cycle_power_dyadic_inner_offset_outer_full_or_island in the count-free dyadic reduction of the cycle power problem.

Consider a tight integer Boolean class model of width 8G where G = 2^j ≥ 2, with exact dyadic ownership and coverage at all distances from 1 to 8G−1. Use coordinates relative to p. Assume that at width 4G if j ≥ 2 every class meeting the middle half of any such model contains both outer quarters or consists of the two outer eighths and the central quarter. Take 2 ≤ r ≤ G+1 with the class at r containing 4G+1. Suppose that class is missing at least one bit in its outer eighths. Some class rooted at u with 2G+r < u ≤ 4G+1 contains 4G+1, 4G+r and 8G+r.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_inner_offset_moving_owner (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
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
    (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ G+1)
    (T4 : x (p+(r:ℤ)) (4*G+1-r) = true)
    (miss : ¬ ∀ c < G, x (p+(r:ℤ)) c = true ∧ x (p+(r:ℤ)) (c+7*G) = true) :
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
  have T8 := hH r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) T4
  obtain ⟨u,hu,hu',u4,u8⟩ := cov (4*G+1) (8*G+r) (by omega) (by omega) (by omega)
  have hu1 : 2*G+1 < u := by
    by_contra! h
    have U := hH u (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) u4
    have := oH u r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega)
      (by omega) u4 U T4 T8
    omega
  have hu2 : 2*G+r < u := by
    by_contra! h
    have U := lQ u (2*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega) u8
    have left := (cycle_power_dyadic_full_class_projected_anchor j x htight hexact hcover p ih
      G hG hg u (4*G+1) (by omega) (by omega) u4).2
    obtain ⟨s,hs,hs',s2,s8⟩ := cov (2*G+r) (8*G+1) (by omega) (by omega) (by omega)
    by_cases k : s ≤ r
    · have w := hH s (2*G+r) (6*G+r) (by omega) (by omega) (by omega) (by omega) s2
      obtain ⟨F,_,R⟩ := cycle_power_dyadic_projected_high_anchor j x htight hexact hcover p G hG hg ih
        s (6*G+r) (by omega) (by omega) w
      rcases k.eq_or_lt with e|lt
      · exact miss (by rwa [← e])
      exact R r (8*G+1) lt (by omega) (by omega) T8
    by_cases k' : s ≤ G+r
    · have w := hQ s (2*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega) s2
      have := oQ s u (2*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega)
        (by omega) s2 w U u8
      omega
    by_cases k'' : s ≤ 2*G+1
    · exact left s (2*G+r) (by omega) (by omega) (by omega) s2
    have w := lH s (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) s8
    have := oH s r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) (by omega) w s8 T4 T8
    omega
  have w := lH u (4*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega) u8
  exact ⟨u,hu2,hu,u4,w,u8⟩
