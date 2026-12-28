import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetCrossingOwners
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetMovingOwner
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetFarOrCentral
import AFTD.Kb.Tcs.CyclePowerDyadicTopSwitchQuarters
import AFTD.Kb.Tcs.CyclePowerDyadicQuarterAnchorExclusions

/-!
# cycle_power_dyadic_inner_offset_early_or_central_quarters

Topic: combinatorics   Node: 80a0b075e207

Provenance: helper lemma. OP-205, RT-1, IN-2899 (arXiv:2610.15635). Helper for cycle_power_dyadic_inner_offset_outer_full_or_island in the count-free dyadic reduction of the cycle power problem.

Consider a tight integer Boolean class model of width 8G where G = 2^j ≥ 2, with exact dyadic ownership and coverage at all distances from 1 to 8G−1. Use coordinates relative to p. Assume that at width 4G if j ≥ 2 every class meeting the middle half of any such model contains both outer quarters or consists of the two outer eighths and the central quarter. Take 2 ≤ r ≤ G+1 with the class at r containing 4G+1. Suppose that class is missing at least one bit in its outer eighths. Either some root in [2,r] contains r, 4G+r and 8G+1, or there is a root s in (r,2G+1] with both outer quarters full that contains 6G+1 and 8G+1.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_inner_offset_early_or_central_quarters (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (∃ s, r < s ∧ s ≤ 2*G+1 ∧ X s (6*G+1) ∧ X s (8*G+1) ∧
      ∀ c < 2*G, x (p+(s:ℤ)) c = true ∧ x (p+(s:ℤ)) (c+6*G) = true) := by
  rcases cycle_power_dyadic_inner_offset_crossing_owners j x htight hexact hcover p
    G hG hg ih r hr hr' T4 miss with h|⟨b,hb,hb',_,b8,b12⟩
  · exact Or.inl h
  obtain ⟨u,hu,hu',_,U4,_⟩ := cycle_power_dyadic_inner_offset_moving_owner j x htight hexact hcover p
    G hG hg ih r hr hr' T4 miss
  obtain ⟨_,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  rcases cycle_power_dyadic_inner_offset_far_or_central j x htight hexact hcover p G hG hg ih
      r hr hr' T4 r hr hr' u hu hu' U4 with ⟨s,hs,hs',S6,S8⟩|⟨t,ht,ht',_,t8,t12⟩
  swap
  · have := oH b t (8*G+1) (12*G+1) (by omega) (by omega) (by omega) (by omega)
      (by omega) b8 b12 t8 t12
    omega
  right
  have T8 := hH r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) T4
  have S2 := lH s (2*G+1) (6*G+1) (by omega) (by omega) (by omega) (by omega) S6
  obtain ⟨z,hz,hz',F⟩ := cycle_power_dyadic_top_switch_quarters j x htight hexact hcover G hG hg ih
    (p+2*(G:ℤ)+1) (p+4*(G:ℤ)+1) (by omega) (2*G+1-s) (4*G+1-r)
    (by omega) (by omega) (by omega)
    (by rwa [show p+2*(G:ℤ)+1-((2*G+1-s:ℕ):ℤ)=p+(s:ℤ) by omega,
      show 2*G+1-s+4*G=6*G+1-s by omega])
    (by rwa [show p+4*(G:ℤ)+1-((4*G+1-r:ℕ):ℤ)=p+(r:ℤ) by omega])
  let q := (z-p).toNat
  have eq : z=p+(q:ℤ) := by unfold q; omega
  rw [eq] at F
  obtain ⟨L,R⟩ := cycle_power_dyadic_quarter_anchor_exclusions j x htight hexact hcover p G hG hg q F
  have rq : r < q := by
    by_contra! h
    by_cases k : r=q
    · apply miss
      intro c hc
      rw [k]
      exact ⟨(F c (by omega)).1,by rw [show c+7*G=c+G+6*G by omega]; exact (F _ (by omega)).2⟩
    exact R r (8*G+1) (by omega) (by omega) (by omega) T8
  have qs : q ≤ s := by
    by_contra! h
    exact L s (2*G+1) h (by omega) (by omega) S2
  have e : q = s := by
    by_contra h
    exact R s (8*G+1) (by omega) (by omega) (by omega) S8
  exact ⟨s,by omega,hs',S6,S8,by rwa [← e]⟩
