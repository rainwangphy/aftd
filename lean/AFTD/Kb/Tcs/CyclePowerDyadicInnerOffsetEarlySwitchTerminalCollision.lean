import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetMovingOwner
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetAdjacentSwitch
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_inner_offset_early_switch_terminal_collision

Topic: combinatorics   Node: 04b7c524eac0

Provenance: helper lemma. OP-205, RT-1, IN-2899 (arXiv:2610.15635). Helper for cycle_power_dyadic_inner_offset_outer_full_or_island in the count-free dyadic reduction of the cycle power problem.

Consider a tight integer Boolean class model of width 8G where G = 2^j ≥ 2, with exact dyadic ownership and coverage at all distances from 1 to 8G−1. Use coordinates relative to p. Assume that at width 4G if j ≥ 2 every class meeting the middle half of any such model contains both outer quarters or consists of the two outer eighths and the central quarter. Let 2≤r≤G and suppose class r contains 4G+1 and misses some outer eighth offset. Let b in [2,r] contain r and 4G+r. For r<m≤G+1, it is impossible that m contains 2G+m and 6G+m and that 4G+m contains 6G+m and 10G+m.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_inner_offset_early_switch_terminal_collision (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (miss : ¬ ∀ c < G, x (p+(r:ℤ)) c = true ∧ x (p+(r:ℤ)) (c+7*G) = true)
    (b : ℕ) (hb : 2 ≤ b) (hb' : b ≤ r)
    (b1 : x (p+(b:ℤ)) (r-b) = true)
    (b4 : x (p+(b:ℤ)) (4*G+r-b) = true)
    (m : ℕ) (hm : r < m) (hm' : m ≤ G+1)
    (M2 : x (p+(m:ℤ)) (2*G+m-m) = true)
    (M6 : x (p+(m:ℤ)) (6*G+m-m) = true)
    (B6 : x (p+((4*G+m:ℕ):ℤ)) (6*G+m-(4*G+m)) = true)
    (B10 : x (p+((4*G+m:ℕ):ℤ)) (10*G+m-(4*G+m)) = true) : False := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  obtain ⟨cov,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  have T8 := hH r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) T4
  obtain ⟨u,hu,hu',_,U4,U8⟩ := cycle_power_dyadic_inner_offset_moving_owner
    j x htight hexact hcover p G hG hg ih r hr (by omega) T4 miss
  obtain ⟨a,ha,Y4,Y6⟩ := hcover (2*G+m-r) (by omega) (by omega) (p+((4*G+r:ℕ):ℤ))
  let y := p+((4*G+r:ℕ):ℤ)-(a:ℤ)
  have hp := cycle_power_dyadic_tight_class_parent (j+3) (j+2)
    (by omega) (by omega) (x y) (htight y)
  rw [show j+2-1=j+1 by omega] at hp
  by_cases e : 4*G ≤ a
  · have w := (hp (a-4*G) (by omega)).1 (by omega)
      (by rw [show a-4*G+2^(j+3)-2^(j+2)=a by omega]; exact Y4)
    have z := rt1h_own (j+3) x hexact (j+2) (by omega) y (p+(b:ℤ)) (a-4*G) a
      (r-b) (4*G+r-b) (by omega) (by omega) (by omega) (by omega)
      (by unfold y; omega) w Y4 b1 b4
    unfold y at z
    rw [z,show a+(2*G+m-r)=6*G+m-b by omega] at Y6
    obtain ⟨A,_,R⟩ := cycle_power_dyadic_projected_high_anchor j x htight hexact hcover p G hG hg ih
      b (6*G+m) (by omega) (by omega) Y6
    rcases hb'.eq_or_lt with eq|lt
    · exact miss (by rwa [← eq])
    exact R r (8*G+1) lt (by omega) (by omega) T8
  let v := 4*G+r-a
  rw [show p+((4*G+r:ℕ):ℤ)-(a:ℤ)=p+(v:ℤ) by unfold v; omega] at Y4 Y6
  have eq : v+a=4*G+r := by unfold v; omega
  have v4 : x (p+(v:ℤ)) (4*G+r-v) = true := by rwa [show 4*G+r-v=a by omega]
  have v6 : x (p+(v:ℤ)) (6*G+m-v) = true := by rwa [show 6*G+m-v=a+(2*G+m-r) by omega]
  by_cases k : v ≤ 2*G+r
  · have w := hH v (4*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega) v4
    have := oH v u (4*G+r) (8*G+r) (by omega) (by omega) (by omega) (by omega)
      (by omega) v4 w U4 U8
    omega
  by_cases k' : v ≤ 2*G+m
  · have w := lH v (2*G+m) (6*G+m) (by omega) (by omega) (by omega) (by omega) v6
    have := oH v m (2*G+m) (6*G+m) (by omega) (by omega) (by omega) (by omega)
      (by omega) w v6 M2 M6
    omega
  have w := hH v (6*G+m) (10*G+m) (by omega) (by omega) (by omega) (by omega) v6
  have := oH v (4*G+m) (6*G+m) (10*G+m) (by omega) (by omega) (by omega) (by omega)
    (by omega) v6 w B6 B10
  omega
