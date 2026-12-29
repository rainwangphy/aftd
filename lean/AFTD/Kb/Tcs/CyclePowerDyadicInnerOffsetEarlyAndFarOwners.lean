import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetExtendedMovingOwner
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetFarOrCentral

/-!
# cycle_power_dyadic_inner_offset_early_and_far_owners

Topic: combinatorics   Node: da05e3e5ddd5

Provenance: helper lemma. OP-205, RT-1, IN-2899 (arXiv:2610.15635). Helper for cycle_power_dyadic_inner_offset_outer_full_or_island in the count-free dyadic reduction of the cycle power problem.

Consider a tight integer Boolean class model of width 8G where G = 2^j ≥ 2, with exact dyadic ownership and coverage at all distances from 1 to 8G−1. Use coordinates relative to p. Assume that at width 4G if j ≥ 2 every class meeting the middle half of any such model contains both outer quarters or consists of the two outer eighths and the central quarter. Let 2≤r≤G and r≤k≤G+1. Suppose class r contains 4G+1. No root in [2,2G+1] contains 6G+1, and no root in [2,k] contains both 2G+k and 6G+k. Then some t in (4G+k,6G+1] contains 6G+1, 8G+1 and 12G+1. Some b in [2,k] contains k, 4G+k and 8G+1.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_inner_offset_early_and_far_owners (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ G)
    (T4 : x (p+(r:ℤ)) (4*G+1-r) = true)

    (no : ∀ t : ℕ, 2 ≤ t → t ≤ 2*G+1 → x (p+(t:ℤ)) (6*G+1-t) = true → False)
    (k : ℕ) (hk : r ≤ k) (hk' : k ≤ G+1)
    (block : ∀ b : ℕ, 2 ≤ b → b ≤ k → x (p+(b:ℤ)) (2*G+k-b) = true →
      x (p+(b:ℤ)) (6*G+k-b) = true → False) :
    let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
    (∃ t, 4*G+k < t ∧ t ≤ 6*G+1 ∧ X t (6*G+1) ∧ X t (8*G+1) ∧ X t (12*G+1)) ∧
    (∃ b, 2 ≤ b ∧ b ≤ k ∧ X b k ∧ X b (4*G+k) ∧ X b (8*G+1)) := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  obtain ⟨cov,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  have T8 := hH r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) T4
  obtain ⟨u,hu,hu',_,U4,U8⟩ := cycle_power_dyadic_inner_offset_extended_moving_owner
    j x htight hexact hcover p G hG hg ih r hr hr' T4 k hk hk' block
  rcases cycle_power_dyadic_inner_offset_far_or_central j x htight hexact hcover p G hG hg ih
    r hr (by omega) T4 k (by omega) hk' u hu hu' U4 with ⟨s,hs,hs',s6,_⟩|⟨t,ht,ht',t6,t8,t12⟩
  · exact False.elim (no s hs hs' s6)
  refine ⟨⟨t,ht,ht',t6,t8,t12⟩,?_⟩
  obtain ⟨b,hb,hb',b4,b8⟩ := cov (4*G+k) (8*G+1) (by omega) (by omega) (by omega)
  by_cases aa : b ≤ k
  · have w := lH b k (4*G+k) (by omega) (by omega) (by omega) (by omega) b4
    exact ⟨b,by omega,aa,w,b4,b8⟩
  by_cases aa' : b ≤ 2*G+1
  · have w := hH b (4*G+k) (8*G+k) (by omega) (by omega) (by omega) (by omega) b4
    have := oH b u (4*G+k) (8*G+k) (by omega) (by omega) (by omega) (by omega) (by omega)
      b4 w U4 U8
    omega
  by_cases aa'' : b ≤ 4*G+1
  · have w := lH b (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) b8
    have := oH b r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) (by omega) w b8 T4 T8
    omega
  have w := hH b (8*G+1) (12*G+1) (by omega) (by omega) (by omega) (by omega) b8
  have := oH b t (8*G+1) (12*G+1) (by omega) (by omega) (by omega) (by omega)
    (by omega) b8 w t8 t12
  omega
