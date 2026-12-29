import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetEarlyOrCentralQuarters
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetNoAdjacentSwitch
import AFTD.Kb.Tcs.CyclePowerDyadicTopSwitchQuarters

/-!
# cycle_power_dyadic_inner_offset_first_early_switch

Topic: combinatorics   Node: 08b9d741d747

Provenance: helper lemma. OP-205, RT-1, IN-2899 (arXiv:2610.15635). Helper for cycle_power_dyadic_inner_offset_outer_full_or_island in the count-free dyadic reduction of the cycle power problem.

Consider a tight integer Boolean class model of width 8G where G = 2^j ≥ 2, with exact dyadic ownership and coverage at all distances from 1 to 8G−1. Use coordinates relative to p. Assume that at width 4G if j ≥ 2 every class meeting the middle half of any such model contains both outer quarters or consists of the two outer eighths and the central quarter. Take 2 ≤ r ≤ G with 4G+1 in class r and some outer eighth offset missing there. Suppose no root s in [2,2G+1] contains 6G+1. There is an m with r<m≤2G such that the root m−2G has both outer quarters full and no root t in [2,m] contains 4G+m.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_inner_offset_first_early_switch (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (no : ∀ t : ℕ, 2 ≤ t → t ≤ 2*G+1 → x (p+(t:ℤ)) (6*G+1-t) = true → False) :
    ∃ m : ℕ, r < m ∧ m ≤ 2*G ∧
      (∀ c < 2*G, x (p+(m:ℤ)-2*(G:ℤ)) c = true ∧
        x (p+(m:ℤ)-2*(G:ℤ)) (c+6*G) = true) ∧
      (∀ t : ℕ, 2 ≤ t → t ≤ m → x (p+(t:ℤ)) (4*G+m-t) = true → False) := by
  classical
  rcases cycle_power_dyadic_inner_offset_early_or_central_quarters j x htight hexact hcover p G hG hg ih
    r hr (by omega) T4 miss with ⟨b,hb,hb',_,b4,_⟩|⟨s,hs,hs',s6,_⟩
  swap
  · exact False.elim (no s (by omega) hs' s6)
  let R := fun v : ℕ => ∃ a : ℕ, a < 2*G ∧ x (p+(v:ℤ)-(a:ℤ)) (a+4*G) = true
  have start : R r := by
    refine ⟨r-b,by omega,?_⟩
    rwa [show p+(r:ℤ)-((r-b:ℕ):ℤ)=p+(b:ℤ) by omega,
      show r-b+4*G=4*G+r-b by omega]
  have stop : ¬R (2*G) := by
    rintro ⟨a,ha,h⟩
    obtain ⟨s,hs,hs',z⟩ := cycle_power_dyadic_inner_offset_no_adjacent_switch j x htight hexact hcover p G hG hg
      ih r hr hr' T4 (2*G-a) (by omega) (by omega)
      (by rwa [show p+((2*G-a:ℕ):ℤ)=p+((2*G:ℕ):ℤ)-(a:ℤ) by omega,
        show 6*G-(2*G-a)=a+4*G by omega])
    exact no s hs hs' z
  have ex : ∃ v : ℕ, r ≤ v ∧ ¬ R v := ⟨2*G, by omega, stop⟩
  let m := Nat.find ex
  have lo : r ≤ m := (Nat.find_spec ex).1
  have nr : ¬R m := (Nat.find_spec ex).2
  have high : m ≤ 2*G := Nat.find_min' ex ⟨by omega,stop⟩
  have lt : r < m := lt_of_le_of_ne lo (by intro e; exact nr (e ▸ start))
  have prev : R (m-1) := by
    by_contra no'
    exact Nat.find_min ex (show m-1 < Nat.find ex from show m-1 < m by omega) ⟨by omega,no'⟩
  obtain ⟨a,ha,A⟩ := prev
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  obtain ⟨c,hc,l,u⟩ := hcover (4*G) (by omega) (by omega) (p+(m:ℤ))
  have hc' : 2*G ≤ c := by
    by_contra! h
    exact nr ⟨c,h,u⟩
  obtain ⟨q,hq,hq',F⟩ := cycle_power_dyadic_top_switch_quarters j x htight hexact hcover
    G hG hg ih (p+((m-1:ℕ):ℤ)) (p+(m:ℤ)) (by omega) a c ha hc' (by omega) A l
  refine ⟨m,lt,high,by rwa [show p+(m:ℤ)-2*(G:ℤ)=q by omega],?_⟩
  intro t ht ht' h
  apply nr
  refine ⟨m-t,by omega,?_⟩
  rwa [show p+(m:ℤ)-((m-t:ℕ):ℤ)=p+(t:ℤ) by omega,show m-t+4*G=4*G+m-t by omega]
