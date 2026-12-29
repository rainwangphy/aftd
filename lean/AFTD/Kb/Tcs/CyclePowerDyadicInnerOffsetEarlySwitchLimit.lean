import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicQuarterAnchorExclusions
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetEarlyAndFarOwners
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetAdjacentSwitch
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetEarlyConsecutiveCollision

/-!
# cycle_power_dyadic_inner_offset_early_switch_limit

Topic: combinatorics   Node: 2af0d691f5d8

Provenance: helper lemma. OP-205, RT-1, IN-2899 (arXiv:2610.15635). Helper for cycle_power_dyadic_inner_offset_outer_full_or_island in the count-free dyadic reduction of the cycle power problem.

Consider a tight integer Boolean class model of width 8G where G = 2^j ≥ 2, with exact dyadic ownership and coverage at all distances from 1 to 8G−1. Use coordinates relative to p. Assume that at width 4G if j ≥ 2 every class meeting the middle half of any such model contains both outer quarters or consists of the two outer eighths and the central quarter. Take 2≤r≤G with 4G+1 in class r and some outer eighth offset missing there. Suppose no root in [2,2G+1] contains 6G+1. Take r<m≤G+1 with both outer quarters full at m−2G and no root in [2,m] containing 4G+m. Then m contains 2G+m and 6G+m, and some t in [4G+m,6G+1] contains 6G+1, 8G+1 and 12G+1.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_inner_offset_early_switch_limit (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (no : ∀ t : ℕ, 2 ≤ t → t ≤ 2*G+1 → x (p+(t:ℤ)) (6*G+1-t) = true → False)
    (m : ℕ) (hm : r < m) (hm' : m ≤ G+1)
    (F : ∀ c < 2*G, x (p+(m:ℤ)-2*(G:ℤ)) c = true ∧
      x (p+(m:ℤ)-2*(G:ℤ)) (c+6*G) = true)
    (stop : ∀ t : ℕ, 2 ≤ t → t ≤ m → x (p+(t:ℤ)) (4*G+m-t) = true → False) :
    let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
    X m (2*G+m) ∧ X m (6*G+m) ∧
      ∃ t, 4*G+m ≤ t ∧ t ≤ 6*G+1 ∧ X t (6*G+1) ∧ X t (8*G+1) ∧ X t (12*G+1) := by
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
  have pair (k : ℕ) (hk : r ≤ k) (hk' : k ≤ G+1) (km : k < m) :=
    cycle_power_dyadic_inner_offset_early_and_far_owners j x htight hexact hcover p G hG hg ih r hr hr'
      T4 no k hk hk' (by
        intro b hb hb' _ z
        apply prev (b+2*G-m) (6*G+k+2*G-m) (by omega) (by omega) (by omega)
        dsimp only [q]
        rwa [show p+(m:ℤ)-2*(G:ℤ)+((b+2*G-m:ℕ):ℤ)=p+(b:ℤ) by omega,
          show 6*G+k+2*G-m-(b+2*G-m)=6*G+k-b by omega])
  have limit : m ≤ G+1 := hm'
  obtain ⟨t,ht,ht',t6,t8,t12⟩ := (pair (m-1) (by omega) (by omega) (by omega)).1
  have ex : ∃ s : ℕ, 2 ≤ s ∧ s ≤ m ∧ x (p+(s:ℤ)) (2*G+m-s) = true ∧
      x (p+(s:ℤ)) (6*G+m-s) = true := by
    by_contra noS
    obtain ⟨b,hb,hb',_,b4,_⟩ := (cycle_power_dyadic_inner_offset_early_and_far_owners
      j x htight hexact hcover p G hG hg ih r hr hr' T4 no m (by omega) limit
      (fun s l v a y => noS ⟨s,l,v,a,y⟩)).2
    exact stop b hb hb' b4
  obtain ⟨s,hs,hs',low,z⟩ := ex
  obtain ⟨A,L,R⟩ := cycle_power_dyadic_projected_high_anchor j x htight hexact hcover p G hG hg ih s
    (6*G+m) (by omega) (by omega) z
  have rs : r < s := by
    by_contra! h
    rcases h.eq_or_lt with e|lt
    · exact miss (by rwa [← e])
    exact R r (8*G+1) lt (by omega) (by omega) T8
  have eq : s = m := by
    by_contra n
    obtain ⟨b,hb,hb',b1,b5,_⟩ := (pair (s-1) (by omega) (by omega) (by omega)).2
    obtain ⟨f,hf,hf',f1,f5,_⟩ := (pair s (by omega) (by omega) (by omega)).2
    have fe : f=s := by
      by_contra h
      exact L f s (by omega) le_rfl (by omega) f1
    rw [fe,show 4*G+s-s=4*G by omega] at f5
    apply cycle_power_dyadic_inner_offset_early_consecutive_collision j x htight hexact hcover p G hG hg
      q F (s-1) (by unfold q; omega) (by unfold q; omega) b hb' (by omega) b1 b5
    rwa [Nat.sub_add_cancel (show 1 ≤ s by omega)]
  rw [eq] at low z
  exact ⟨low,z,t,by omega,ht',t6,t8,t12⟩
