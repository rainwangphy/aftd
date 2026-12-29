import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicQuarterAnchorExclusions
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetEarlyAndFarOwners
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_inner_offset_late_switch_early_intervals

Topic: combinatorics   Node: eff10a1868a0

Provenance: helper lemma. OP-205, RT-1, IN-2899 (arXiv:2610.15635). Helper for cycle_power_dyadic_inner_offset_outer_full_or_island in the count-free dyadic reduction of the cycle power problem.

Consider a tight integer Boolean class model of width 8G where G = 2^j ≥ 2, with exact dyadic ownership and coverage at all distances from 1 to 8G−1. Use coordinates relative to p. Assume that at width 4G if j ≥ 2 every class meeting the middle half of any such model contains both outer quarters or consists of the two outer eighths and the central quarter. Take 2≤r≤G with 4G+1 in class r and no root in [2,2G+1] containing 6G+1. Suppose G+1<m≤2G and the class at m−2G has both outer quarters full. For every r≤k≤G+1 some b in [2,r] contains every vertex from r to k and also 4G+k and 8G+1.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_inner_offset_late_switch_early_intervals (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (m : ℕ) (hm : G+1 < m) (hm' : m ≤ 2*G)
    (F : ∀ c < 2*G, x (p+(m:ℤ)-2*(G:ℤ)) c = true ∧
      x (p+(m:ℤ)-2*(G:ℤ)) (c+6*G) = true)
    (k : ℕ) (hk : r ≤ k) (hk' : k ≤ G+1) :
    let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
    ∃ b, 2 ≤ b ∧ b ≤ r ∧ X b (4*G+k) ∧ X b (8*G+1) ∧
      ∀ v, r ≤ v → v ≤ k → X b v := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  obtain ⟨cov,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  let q := p+(m:ℤ)-2*(G:ℤ)
  obtain ⟨L,R⟩ := cycle_power_dyadic_quarter_anchor_exclusions j x htight hexact hcover
    q G hG hg 0 (by simpa [q] using F)
  have pair (i : ℕ) (hi : r ≤ i) (hi' : i ≤ G+1) :=
    (cycle_power_dyadic_inner_offset_early_and_far_owners j x htight hexact hcover p G hG hg ih r hr hr'
      T4 no i hi hi' (by
        intro b hb hb' _ z
        apply R (b+2*G-m) (6*G+i+2*G-m) (by omega) (by omega) (by omega)
        dsimp only [q]
        rwa [show p+(m:ℤ)-2*(G:ℤ)+((b+2*G-m:ℕ):ℤ)=p+(b:ℤ) by omega,
          show 6*G+i+2*G-m-(b+2*G-m)=6*G+i-b by omega])).2
  obtain ⟨b,hb,hb',bk,b4,b8⟩ := pair k hk hk'
  have all (v : ℕ) (hv : r ≤ v) (hv' : v ≤ k) :
      b ≤ v ∧ x (p+(b:ℤ)) (v-b) = true := by
    obtain ⟨c,hc,hc',cv,c4,_⟩ := pair v hv (by omega)
    obtain ⟨a,ha,l,u⟩ := hcover (4*G+k-v) (by omega) (by omega) (p+(v:ℤ))
    let y := p+(v:ℤ)-(a:ℤ)
    have hp := cycle_power_dyadic_tight_class_parent (j+3) (j+2)
      (by omega) (by omega) (x y) (htight y)
    rw [show j+2-1=j+1 by omega] at hp
    by_cases top : 2*G ≤ a
    · have w := (hp a (by omega)).2 (by omega) l
      have := rt1h_own (j+3) x hexact (j+2) (by omega) y (p+(c:ℤ))
        a (a+2^(j+3)-2^(j+2)) (v-c) (4*G+v-c) (by omega) (by omega) rfl (by omega)
        (by unfold y; omega) l w cv c4
      unfold y at this
      omega
    by_cases near : 2*G ≤ a+k-v
    · exfalso
      have left := (cycle_power_dyadic_quarter_anchor_exclusions j x htight hexact hcover y G hG hg
        (a+m-(v+2*G)) (by rwa [show y+((a+m-(v+2*G):ℕ):ℤ)=p+(m:ℤ)-2*(G:ℤ) by unfold y; omega])).1
      exact left 0 a (by omega) (by omega) (by omega) (by simpa [y] using l)
    have w := (hp (a+k-v) (by omega)).1 (by omega)
      (by rw [show a+k-v+2^(j+3)-2^(j+2)=a+(4*G+k-v) by omega]; exact u)
    have z := rt1h_own (j+3) x hexact (j+2) (by omega) y (p+(b:ℤ))
      (a+k-v) (a+(4*G+k-v)) (k-b) (4*G+k-b) (by omega) (by omega) (by omega)
      (by omega) (by unfold y; omega) w u bk b4
    unfold y at z
    exact ⟨by omega,by rwa [z,show a=v-b by omega] at l⟩
  exact ⟨b,hb,(all r le_rfl hk).1,b4,b8,fun v a d => (all v a d).2⟩
