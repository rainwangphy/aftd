import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetMovingOwner
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules

/-!
# cycle_power_dyadic_inner_offset_crossing_owners

Topic: combinatorics   Node: 3264f08fd220

Provenance: helper lemma. OP-205, RT-1, IN-2899 (arXiv:2610.15635). Helper for cycle_power_dyadic_inner_offset_outer_full_or_island in the count-free dyadic reduction of the cycle power problem.

Consider a tight integer Boolean class model of width 8G where G = 2^j ≥ 2, with exact dyadic ownership and coverage at all distances from 1 to 8G−1. Use coordinates relative to p. Assume that at width 4G if j ≥ 2 every class meeting the middle half of any such model contains both outer quarters or consists of the two outer eighths and the central quarter. Take 2 ≤ r ≤ G+1 with the class at r containing 4G+1. Suppose that class is missing at least one bit in its outer eighths. Either some root in [2,r] contains r, 4G+r and 8G+1, or some root in (4G+1,4G+r] contains 4G+r, 8G+1 and 12G+1.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_inner_offset_crossing_owners (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (∃ s, 2 ≤ s ∧ s ≤ r ∧ X s r ∧ X s (4*G+r) ∧ X s (8*G+1)) ∨
    (∃ s, 4*G+1 < s ∧ s ≤ 4*G+r ∧ X s (4*G+r) ∧ X s (8*G+1) ∧ X s (12*G+1)) := by
  obtain ⟨u,hu,hu',_,U4,U8⟩ := cycle_power_dyadic_inner_offset_moving_owner j x htight hexact hcover p
    G hG hg ih r hr hr' T4 miss
  obtain ⟨cov,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  have T8 := hH r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) T4
  obtain ⟨b,hb,hb',b4,b8⟩ := cov (4*G+r) (8*G+1) (by omega) (by omega) (by omega)
  by_cases k : b ≤ r
  · have w := lH b r (4*G+r) (by omega) (by omega) (by omega) (by omega) b4
    exact Or.inl ⟨b,by omega,k,w,b4,b8⟩
  by_cases k' : b ≤ 2*G+1
  · have w := hH b (4*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega) b4
    have := oH b u (4*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega) (by omega)
      b4 w U4 U8
    omega
  by_cases k'' : b ≤ 4*G+1
  · have w := lH b (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) b8
    have := oH b r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) (by omega) w b8 T4 T8
    omega
  have w := hH b (8*G+1) (12*G+1) (by omega) (by omega) (by omega) (by omega) b8
  exact Or.inr ⟨b,by omega,hb,b4,b8,w⟩
