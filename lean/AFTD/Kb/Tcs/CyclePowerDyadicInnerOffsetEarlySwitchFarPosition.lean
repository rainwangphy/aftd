import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicQuarterAnchorExclusions
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicTopSwitchQuarters
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_inner_offset_early_switch_far_position

Topic: combinatorics   Node: 494e9c58e0e3

Provenance: helper lemma. OP-205, RT-1, IN-2899 (arXiv:2610.15635). Helper for cycle_power_dyadic_inner_offset_outer_full_or_island in the count-free dyadic reduction of the cycle power problem.

Consider a tight integer Boolean class model of width 8G where G = 2^j ≥ 2, with exact dyadic ownership and coverage at all distances from 1 to 8G−1. Use coordinates relative to p. Assume that at width 4G if j ≥ 2 every class meeting the middle half of any such model contains both outer quarters or consists of the two outer eighths and the central quarter. Take 2≤r≤G with 4G+1 in class r and r<m≤G+1 with both outer quarters full at m−2G. Assume no root in [2,m] contains 4G+m, and m contains 2G+m and 6G+m. Any t in [4G+m,6G+1] containing 8G+1 and 12G+1 equals 4G+m.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_inner_offset_early_switch_far_position (j : ℕ) (x : ℤ → ℕ → Bool)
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

    (m : ℕ) (hm : r < m) (hm' : m ≤ G+1)
    (F : ∀ c < 2*G, x (p+(m:ℤ)-2*(G:ℤ)) c = true ∧
      x (p+(m:ℤ)-2*(G:ℤ)) (c+6*G) = true)
    (stop : ∀ t : ℕ, 2 ≤ t → t ≤ m → x (p+(t:ℤ)) (4*G+m-t) = true → False)
    (M2 : x (p+(m:ℤ)) (2*G+m-m) = true)
    (M6 : x (p+(m:ℤ)) (6*G+m-m) = true)
    (t : ℕ) (ht : 4*G+m ≤ t) (ht' : t ≤ 6*G+1)
    (t8 : x (p+(t:ℤ)) (8*G+1-t) = true)
    (t12 : x (p+(t:ℤ)) (12*G+1-t) = true) : t = 4*G+m := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  obtain ⟨cov,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  have T8 := hH r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) T4
  let q := p+(m:ℤ)-2*(G:ℤ)
  have prev := (cycle_power_dyadic_quarter_anchor_exclusions j x htight hexact hcover
    q G hG hg 0 (by simpa [q] using F)).2
  have corner : x (p+(m:ℤ)) (2*G-1) = true := by
    obtain ⟨a,ha,l,u⟩ := hcover (4*G+1) (by omega) (by omega) (p+((2*G+m-1:ℕ):ℤ))
    let y := p+((2*G+m-1:ℕ):ℤ)-(a:ℤ)
    have hp := cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega) (by omega) (x y) (htight y)
    rw [show j+2-1=j+1 by omega] at hp
    by_cases h : 2*G ≤ a
    · have w := (hp a (by omega)).2 (by omega) l
      exfalso
      apply prev (4*G-1-a) (8*G-1) (by omega) (by omega) (by omega)
      dsimp only [q]
      rw [show p+(m:ℤ)-2*(G:ℤ)+((4*G-1-a:ℕ):ℤ)=y by unfold y; omega,
          show 8*G-1-(4*G-1-a)=a+2^(j+3)-2^(j+2) by omega]
      exact w
    by_cases low : a+1 < 2*G
    · have w := (hp (a+1) (by omega)).1 (by omega)
        (by rw [show a+1+2^(j+3)-2^(j+2)=a+(4*G+1) by omega]; exact u)
      have := rt1h_own (j+3) x hexact (j+2) (by omega) y (p+(m:ℤ))
        (a+1) (a+(4*G+1)) (2*G+m-m) (6*G+m-m) (by omega) (by omega) (by omega) (by omega)
        (by unfold y; omega) w u M2 M6
      unfold y at this
      omega
    rwa [show p+((2*G+m-1:ℕ):ℤ)-(a:ℤ)=p+(m:ℤ) by omega,
      show a=2*G-1 by omega] at l
  have A := cycle_power_dyadic_paired_corner_quarters j x htight hexact hcover G hG hg ih
    (p+(m:ℤ)) corner (by simpa using M6)
  have right := (cycle_power_dyadic_quarter_anchor_exclusions j x htight hexact hcover p G hG hg m A).2
  obtain ⟨v,hv,hv',v4,v8⟩ := cov (4*G+m) (8*G+1) (by omega) (by omega) (by omega)
  by_cases a : v ≤ m
  · exact False.elim (stop v (by omega) a v4)
  by_cases b : v ≤ 2*G+1
  · exact False.elim (right v (8*G+1) (by omega) (by omega) (by omega) v8)
  by_cases c : v ≤ 4*G+1
  · have l := lH v (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) v8
    have := oH v r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega)
      (by omega) l v8 T4 T8
    omega
  have w := hH v (8*G+1) (12*G+1) (by omega) (by omega) (by omega) (by omega) v8
  have := oH v t (8*G+1) (12*G+1) (by omega) (by omega) (by omega) (by omega)
    (by omega) v8 w t8 t12
  omega
