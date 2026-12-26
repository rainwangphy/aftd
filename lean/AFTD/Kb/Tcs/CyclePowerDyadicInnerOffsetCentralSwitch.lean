import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicTopSwitchQuarters
import AFTD.Kb.Tcs.CyclePowerDyadicQuarterAnchorExclusions
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassMovingCoverConclusion

/-!
# cycle_power_dyadic_inner_offset_central_switch

Topic: combinatorics   Node: 5f6d67880ee6

Provenance: helper lemma. OP-205, RT-1, IN-2665 (arXiv:2610.15635). Integer class model reduction for the cycle power problem. No vertex counts or periodicity used.

Consider a tight integer Boolean class model of width 8G where G = 2^j, with exact dyadic ownership and coverage at every ordinary distance from 1 to 8G−1. Let G ≥ 2. Assume that at width 4G if j ≥ 2, every class meeting the middle half of any such model contains both outer quarters or consists of its two outer eighths and the central quarter. Use coordinates relative to p. Let 2 ≤ r ≤ G and suppose the class at r contains 4G+1. Suppose this class lacks at least one bit in the two outer eighths. If a class at s with 2 ≤ s ≤ 2G+1 contains 6G+1, then some q with r < q ≤ s has both outer quarters full. If s ≤ G+1 then q = s. The class at r has no offsets in [q−r,2G).
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_inner_offset_central_switch (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (s : ℕ) (hs : 2 ≤ s) (hs' : s ≤ 2*G+1)
    (S6 : x (p+(s:ℤ)) (6*G+1-s) = true) :
    ∃ q : ℕ, r < q ∧ q ≤ s ∧ (s = q ∨ G+1 < s) ∧
      (∀ c < 2*G, x (p+(q:ℤ)) c = true ∧ x (p+(q:ℤ)) (c+6*G) = true) ∧
      (∀ b < 2*G, q ≤ r+b → x (p+(r:ℤ)) b = false) := by
  obtain ⟨_,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,_⟩ := sc (4*G) (by omega)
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
  refine ⟨q,rq,qs,?_,F,?_⟩
  · by_cases k : G+1 < s
    · exact Or.inr k
    left
    by_contra h
    have A := (cycle_power_dyadic_full_class_projected_anchor j x htight hexact hcover p ih
      G hG hg s (2*G+1) (by omega) (by omega) S2).2
    exact A q s (by omega) le_rfl (by omega) (F (s-q) (by omega)).1
  intro b hb h
  cases X : x (p+(r:ℤ)) b
  · rfl
  exfalso
  exact L r (r+b) rq h (by omega) (by change x _ _ = _; rwa [Nat.add_sub_cancel_left])
