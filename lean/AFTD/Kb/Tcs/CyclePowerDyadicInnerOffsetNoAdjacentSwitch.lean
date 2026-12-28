import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetAdjacentSwitch
import AFTD.Kb.Tcs.CyclePowerDyadicFarClassLowCornersOfFirstBlock
import AFTD.Kb.Tcs.CyclePowerDyadicCornersImpInitialSegment
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetFarOrCentral
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetDoubleEarlyPair
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetConsecutiveOwnerCollision

/-!
# cycle_power_dyadic_inner_offset_no_adjacent_switch

Topic: combinatorics   Node: f87debd60eaa

Provenance: helper lemma. OP-205, RT-1, IN-2899 (arXiv:2610.15635). Helper for cycle_power_dyadic_inner_offset_outer_full_or_island in the count-free dyadic reduction of the cycle power problem.

Consider a tight integer Boolean class model of width 8G where G = 2^j ≥ 2, with exact dyadic ownership and coverage at all distances from 1 to 8G−1. Use coordinates relative to p. Assume that at width 4G if j ≥ 2 every class meeting the middle half of any such model contains both outer quarters or consists of the two outer eighths and the central quarter. Take 2 ≤ r ≤ G with 4G+1 in the class at r. If a root in [1,2G] contains 6G, then a root in [2,2G+1] contains 6G+1.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_inner_offset_no_adjacent_switch (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (s : ℕ) (hs : 0 < s) (hs' : s ≤ 2*G)
    (S6 : x (p+(s:ℤ)) (6*G-s) = true) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2*G+1 ∧ x (p+(a:ℤ)) (6*G+1-a) = true := by
  by_contra bad
  have no := fun (t : ℕ) (a : 2 ≤ t) (b : t ≤ 2*G+1) (h : x (p+(t:ℤ)) (6*G+1-t) = true) =>
    bad ⟨t,a,b,h⟩
  obtain ⟨_,F,B,_,C8⟩ := cycle_power_dyadic_inner_offset_adjacent_switch j x htight hexact hcover p
    G hG hg ih r hr hr' T4 no s hs hs' S6
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have corners := cycle_power_dyadic_far_class_low_corners_of_first_block j x htight hexact hcover
    (p+1) (r-1) (by omega) (by omega)
    (by
      intro c hc
      rw [show p+1+((2^(j+1):ℕ):ℤ)=p+((2*G+1:ℕ):ℤ) by omega]
      exact (B c (by omega)).1)
    (by rwa [show p+1+((r-1:ℕ):ℤ)=p+(r:ℤ) by omega,show 2^(j+2)-(r-1)=4*G+1-r by omega])
  have U4 := cycle_power_dyadic_corners_imp_initial_segment (j+3) x htight hexact hcover
    _ (j+1) (by omega) corners G (by omega)
  rcases cycle_power_dyadic_inner_offset_far_or_central j x htight hexact hcover p G hG hg ih
      r hr (by omega) T4 (G+1) (by omega) le_rfl (4*G+1) (by omega) le_rfl
      (by rwa [show p+((4*G+1:ℕ):ℤ)=p+1+((2^(j+2):ℕ):ℤ) by omega,
        show 4*G+(G+1)-(4*G+1)=G by omega]) with ⟨a,ha,ha',a6,_⟩|⟨t,ht,ht',_,t8,t12⟩
  · exact no a ha ha' a6
  have early := cycle_power_dyadic_inner_offset_double_early_pair j x htight hexact hcover p
    G hG hg r hr hr' T4 B t (by omega) ht' t8 t12
  obtain ⟨b,hb,hb',b1,b5,_⟩ := early G hr' (by omega)
  obtain ⟨f,hf,hf',f1,f5,f8⟩ := early (G+1) (by omega) le_rfl
  obtain ⟨_,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨_,_,oG⟩ := sc G (by omega)
  have z := hexact 0 (by omega) (p+((G+1:ℕ):ℤ))
  simp at z
  have e := oG f (G+1) (G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega)
    (by omega) f1 f8 (by dsimp only; rw [Nat.sub_self]; simpa using z.1)
    (by dsimp only; rwa [show 8*G+1-(G+1)=7*G by omega])
  apply cycle_power_dyadic_inner_offset_consecutive_owner_collision j x htight hexact hcover p
    G hG hg F b hb hb' b1 (by rw [show 5*G-b=4*G+G-b by omega]; exact b5)
  rw [e,show 4*G+(G+1)-(G+1)=4*G by omega] at f5
  exact f5
