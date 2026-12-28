import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetOwnerSeparation

/-!
# cycle_power_dyadic_inner_offset_far_or_central

Topic: combinatorics   Node: fc6fb10e04b1

Provenance: helper lemma. OP-205, RT-1, IN-2899 (arXiv:2610.15635). Helper for cycle_power_dyadic_inner_offset_outer_full_or_island in the count-free dyadic reduction of the cycle power problem.

Consider a tight integer Boolean class model of width 8G where G = 2^j ≥ 2, with exact dyadic ownership and coverage at all distances from 1 to 8G−1. Use coordinates relative to p. Assume that at width 4G if j ≥ 2 every class meeting the middle half of any such model contains both outer quarters or consists of the two outer eighths and the central quarter. Take 2 ≤ r ≤ G+1 with the class at r containing 4G+1. Let 2 ≤ k ≤ G+1. Suppose a class rooted at u in (2G+k,4G+1] contains 4G+k. Then either some root in [2,2G+1] contains 6G+1 and 8G+1, or some root in (4G+k,6G+1] contains 6G+1, 8G+1 and 12G+1.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_inner_offset_far_or_central (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ G+1)
    (u : ℕ) (hu : 2*G+k < u) (hu' : u ≤ 4*G+1)
    (U4 : x (p+(u:ℤ)) (4*G+k-u) = true) :
    let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
    (∃ s, 2 ≤ s ∧ s ≤ 2*G+1 ∧ X s (6*G+1) ∧ X s (8*G+1)) ∨
    (∃ s, 4*G+k < s ∧ s ≤ 6*G+1 ∧ X s (6*G+1) ∧ X s (8*G+1) ∧ X s (12*G+1)) := by
  obtain ⟨cov,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨s,hs,hs',s6,s8⟩ := cov (6*G+1) (8*G+1) (by omega) (by omega) (by omega)
  by_cases a : s ≤ 2*G+1
  · exact Or.inl ⟨s,by omega,a,s6,s8⟩
  by_cases b : s ≤ 4*G+1
  · have w := lH s (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) s8
    have T8 := hH r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) T4
    have := oH s r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega)
      (by omega) w s8 T4 T8
    omega
  by_cases c : s ≤ 4*G+k
  · exact False.elim (cycle_power_dyadic_inner_offset_owner_separation j x htight hexact hcover p
      G hG hg ih k hk hk' u hu hu' U4 s (by omega) c s6 s8)
  have w := hH s (8*G+1) (12*G+1) (by omega) (by omega) (by omega) (by omega) s8
  exact Or.inr ⟨s,by omega,hs,s6,s8,w⟩
