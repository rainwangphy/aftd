import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetFirstEarlySwitch
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetEarlySwitchLimit
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetEarlySwitchFarPosition
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetFarPositionPair
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetEarlyOrCentralQuarters
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetEarlySwitchTerminalCollision

/-!
# cycle_power_dyadic_inner_offset_late_switch_or_central

Topic: combinatorics   Node: 2d90f96d406d

Provenance: helper lemma. OP-205, RT-1, IN-2899 (arXiv:2610.15635). Helper for cycle_power_dyadic_inner_offset_outer_full_or_island in the count-free dyadic reduction of the cycle power problem.

Consider a tight integer Boolean class model of width 8G where G = 2^j ≥ 2, with exact dyadic ownership and coverage at all distances from 1 to 8G−1. Use coordinates relative to p. Assume that at width 4G if j ≥ 2 every class meeting the middle half of any such model contains both outer quarters or consists of the two outer eighths and the central quarter. Take 2≤r≤G with 4G+1 in class r and some outer eighth offset missing there. Either a root in [2,2G+1] contains 6G+1, or there exists G+1<m≤2G with both outer quarters full at m−2G and no root t in [2,m] containing 4G+m.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_inner_offset_late_switch_or_central (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (miss : ¬ ∀ c < G, x (p+(r:ℤ)) c = true ∧ x (p+(r:ℤ)) (c+7*G) = true) :
    (∃ s : ℕ, 2 ≤ s ∧ s ≤ 2*G+1 ∧ x (p+(s:ℤ)) (6*G+1-s) = true) ∨
    ∃ m : ℕ, G+1 < m ∧ m ≤ 2*G ∧
      (∀ c < 2*G, x (p+(m:ℤ)-2*(G:ℤ)) c = true ∧
        x (p+(m:ℤ)-2*(G:ℤ)) (c+6*G) = true) ∧
      (∀ t : ℕ, 2 ≤ t → t ≤ m → x (p+(t:ℤ)) (4*G+m-t) = true → False) := by
  by_cases central : ∃ s : ℕ, 2 ≤ s ∧ s ≤ 2*G+1 ∧ x (p+(s:ℤ)) (6*G+1-s) = true
  · exact Or.inl central
  have no := fun (s : ℕ) (a : 2 ≤ s) (b : s ≤ 2*G+1) (z : x (p+(s:ℤ)) (6*G+1-s) = true) =>
    central ⟨s,a,b,z⟩
  obtain ⟨m,hm,hm',F,stop⟩ := cycle_power_dyadic_inner_offset_first_early_switch
    j x htight hexact hcover p G hG hg ih r hr hr' T4 miss no
  right
  refine ⟨m,?_,hm',F,stop⟩
  by_contra! lim
  obtain ⟨M2,M6,t,ht,ht',t6,t8,t12⟩ := cycle_power_dyadic_inner_offset_early_switch_limit
    j x htight hexact hcover p G hG hg ih r hr hr' T4 miss no m hm lim F stop
  have eq := cycle_power_dyadic_inner_offset_early_switch_far_position
    j x htight hexact hcover p G hG hg ih r hr hr' T4 m hm lim F stop M2 M6 t ht ht' t8 t12
  subst t
  obtain ⟨B6,B10⟩ := cycle_power_dyadic_inner_offset_far_position_pair
    j x htight hexact hcover p G hG hg ih m (by omega) lim (4*G+m) rfl t6 t8
  rcases cycle_power_dyadic_inner_offset_early_or_central_quarters
    j x htight hexact hcover p G hG hg ih r hr (by omega) T4 miss with ⟨b,hb,hb',b1,b4,_⟩|⟨s,hs,hs',s6,_⟩
  · exact cycle_power_dyadic_inner_offset_early_switch_terminal_collision
      j x htight hexact hcover p G hG hg ih r hr hr' T4 miss b hb hb' b1 b4 m hm lim M2 M6 B6 B10
  exact no s (by omega) hs' s6
