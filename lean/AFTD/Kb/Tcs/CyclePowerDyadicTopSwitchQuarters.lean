import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTopSwitchCorners
import AFTD.Kb.Tcs.CyclePowerDyadicFirstQuarterOfProjectedCorner
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandBlockNeighbourhoodThreeOfOuterFull

/-!
# cycle_power_dyadic_top_switch_quarters

Topic: combinatorics   Node: 605c79cbb8e2

Provenance: helper lemma. OP-205, RT-1, IN-2665 (arXiv:2610.15635). Integer class model reduction for the cycle power problem. No vertex counts or periodicity used.

Consider a tight integer Boolean class model of width 8G where G = 2^j, with exact dyadic ownership and coverage at every ordinary distance from 1 to 8G−1. Let G ≥ 2. Assume that at width 4G if j ≥ 2, every class meeting the middle half of any such model contains both outer quarters or consists of its two outer eighths and the central quarter. Let v ≤ w. Suppose a class at v−a contains v+4G for some 0 ≤ a < 2G, and a class at w−b contains w for some 2G ≤ b < 4G. Then some q with v < q+2G ≤ w has both outer quarters full, meaning it contains every offset in [0,2G) and [6G,8G).
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_paired_corner_quarters (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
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
    (q : ℤ) (l : x q (2*G-1) = true) (u : x q (6*G) = true) :
    ∀ c < 2*G, x q c = true ∧ x q (c+6*G) = true := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  have hj : 1 ≤ j := by
    by_contra! h
    rw [show j=0 by omega] at hG
    norm_num at hG
    omega
  have fst := cycle_power_dyadic_first_quarter_of_projected_corner j x htight hexact hcover ih hj
    q (by rwa [eQ])
  obtain ⟨yt,ye,yc⟩ := rt1f_reflect (j+3) x q htight hexact hcover
  have last := cycle_power_dyadic_first_quarter_of_projected_corner j
    (fun z i => x (q-z) (2^(j+3)-1-i)) yt ye yc ih hj 0
    (by rw [sub_zero, show 2^(j+3)-1-(2^(j+1)-1)=6*G by omega]; exact u)
  intro c hc
  refine ⟨fst _ (by omega),?_⟩
  have k := last (2*G-1-c) (by omega)
  rwa [sub_zero, show 2^(j+3)-1-(2*G-1-c)=c+6*G by omega] at k

theorem cycle_power_dyadic_top_switch_quarters (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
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
    (v w : ℤ) (hle : v ≤ w)
    (a b : ℕ) (ha : a < 2*G) (hb : 2*G ≤ b) (hb' : b < 4*G)
    (high : x (v-(a:ℤ)) (a+4*G) = true) (low : x (w-(b:ℤ)) b = true) :
    ∃ q : ℤ, v < q+2*(G:ℤ) ∧ q+2*(G:ℤ) ≤ w ∧
      ∀ c < 2*G, x q c = true ∧ x q (c+6*G) = true := by
  obtain ⟨q,hq,hq',l,u⟩ := cycle_power_dyadic_top_switch_corners j x htight hexact hcover
    G hG v w hle a b ha hb hb' high low
  exact ⟨q,hq,hq',cycle_power_dyadic_paired_corner_quarters j x htight hexact hcover G hG hg ih q l u⟩
