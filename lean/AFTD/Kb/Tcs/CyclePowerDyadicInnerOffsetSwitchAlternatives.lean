import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetCentralSwitch
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetAdjacentSwitch
import AFTD.Kb.Tcs.CyclePowerDyadicTopSwitchQuarters
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetPositiveOwner
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules

/-!
# cycle_power_dyadic_inner_offset_switch_alternatives

Topic: combinatorics   Node: 15cfbfd5d410

Provenance: helper lemma. OP-205, RT-1, IN-2665 (arXiv:2610.15635). Integer class model reduction for the cycle power problem. No vertex counts or periodicity used.

Consider a tight integer Boolean class model of width 8G where G = 2^j, with exact dyadic ownership and coverage at every ordinary distance from 1 to 8G−1. Let G ≥ 2. Assume that at width 4G if j ≥ 2, every class meeting the middle half of any such model contains both outer quarters or consists of its two outer eighths and the central quarter. Use coordinates relative to p. Let 2 ≤ r ≤ G and suppose the class at r contains 4G+1. Suppose this class lacks at least one bit in the two outer eighths. One of four alternatives holds. (1) Some s in [2,2G+1] contains 6G+1 and there is a q in (r,s] with both outer quarters full. Here q=s if s ≤ G+1 and the class at r omits offsets [q−r,2G). (2) Both 1 and 2G+1 have full outer quarters and G+1 contains 6G and 8G+1. (3) Some s in [1,r] contains 4G+r and a root at or left of zero has full outer quarters with r in its first quarter. (4) Root 1 contains 2G+r and 6G+r, root r lacks both 4G and 8G, and no root in [1,r] contains 4G+r.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_inner_offset_early_switch (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (no2 : ∀ t : ℕ, 0 < t → t ≤ 2*G → x (p+(t:ℤ)) (6*G-t) = true → False) :
    ((∃ s : ℕ, 0 < s ∧ s ≤ r ∧ x (p+(s:ℤ)) (4*G+r-s) = true) ∧
      ∃ q : ℤ, q ≤ p ∧ p+(r:ℤ) < q+2*(G:ℤ) ∧
        ∀ c < 2*G, x q c = true ∧ x q (c+6*G) = true) ∨
    (x (p+1) (2*G+r-1) = true ∧ x (p+1) (6*G+r-1) = true ∧
      x (p+(r:ℤ)) (8*G-r) = false ∧ x (p+(r:ℤ)) (4*G-r) = false ∧
      ∀ t : ℕ, 0 < t → t ≤ r → x (p+(t:ℤ)) (4*G+r-t) = true → False) := by
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  by_cases early : ∃ s : ℕ, 0 < s ∧ s ≤ r ∧ x (p+(s:ℤ)) (4*G+r-s) = true
  · left
    refine ⟨early,?_⟩
    obtain ⟨s,hs,hs',S4⟩ := early
    obtain ⟨b,hb,l,u⟩ := hcover (4*G) (by omega) (by omega) (p+2*(G:ℤ))
    have bh : 2*G ≤ b := by
      by_contra! h
      exact no2 (2*G-b) (by omega) (by omega)
        (by rwa [show p+((2*G-b:ℕ):ℤ)=p+2*(G:ℤ)-(b:ℤ) by omega,
          show 6*G-(2*G-b)=b+4*G by omega])
    obtain ⟨q,hq,hq',F⟩ := cycle_power_dyadic_top_switch_quarters j x htight hexact hcover G hG hg ih
      (p+(r:ℤ)) (p+2*(G:ℤ)) (by omega) (r-s) b (by omega) bh (by omega)
      (by rwa [show p+(r:ℤ)-((r-s:ℕ):ℤ)=p+(s:ℤ) by omega,
        show r-s+4*G=4*G+r-s by omega]) l
    exact ⟨q,by omega,hq,F⟩
  right
  obtain ⟨v,s,hs,hs',casesV,lo,hi⟩ := cycle_power_dyadic_inner_offset_positive_owner j x
    htight hexact hcover p G hG hg ih r hr hr' T4
  have last : v=2*G+r ∧ s ≤ r := by
    rcases casesV with h|h|⟨h,k⟩|h
    · exact False.elim (early ⟨s,hs,by omega,by rwa [show 4*G+r-s=v+4*G-s by omega]⟩)
    · exact False.elim (no2 s hs (by omega) (by rwa [show 6*G-s=v+4*G-s by omega]))
    · exact False.elim (no s k (by omega) (by rwa [show 6*G+1-s=v+4*G-s by omega]))
    exact h
  obtain ⟨F,_,R⟩ := cycle_power_dyadic_projected_high_anchor j x htight hexact hcover p G hG hg
    ih s (v+4*G) (by omega) (by omega) hi
  have ne : s < r := by
    by_contra h
    apply miss
    rwa [show r=s by omega]
  obtain ⟨_,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨_,hH,_⟩ := sc (4*G) (by omega)
  have T8 := hH r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) T4
  have e : s=1 := by
    by_contra h
    exact R r (8*G+1) ne (by omega) (by omega) T8
  refine ⟨?_,?_,?_,?_,fun t a b k => early ⟨t,a,b,k⟩⟩
  · rwa [show p+1=p+(s:ℤ) by omega,show 2*G+r-1=v-s by omega]
  · rwa [show p+1=p+(s:ℤ) by omega,show 6*G+r-1=v+4*G-s by omega]
  · cases h : x (p+(r:ℤ)) (8*G-r)
    · rfl
    exact False.elim (R r (8*G) ne (by omega) (by omega) h)
  cases h : x (p+(r:ℤ)) (4*G-r)
  · rfl
  exact False.elim (R r (8*G) ne (by omega) (by omega)
    (hH r (4*G) (8*G) (by omega) (by omega) (by omega) (by omega) h))

theorem cycle_power_dyadic_inner_offset_switch_alternatives (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (∃ q s : ℕ, r < q ∧ q ≤ s ∧ s ≤ 2*G+1 ∧ (s = q ∨ G+1 < s) ∧
      x (p+(s:ℤ)) (6*G+1-s) = true ∧
      (∀ c < 2*G, x (p+(q:ℤ)) c = true ∧ x (p+(q:ℤ)) (c+6*G) = true) ∧
      (∀ b < 2*G, q ≤ r+b → x (p+(r:ℤ)) b = false)) ∨
    ((∀ c < 2*G, x (p+1) c = true ∧ x (p+1) (c+6*G) = true) ∧
      (∀ c < 2*G, x (p+((2*G+1:ℕ):ℤ)) c = true ∧ x (p+((2*G+1:ℕ):ℤ)) (c+6*G) = true) ∧
      x (p+((G+1:ℕ):ℤ)) (5*G-1) = true ∧ x (p+((G+1:ℕ):ℤ)) (7*G) = true) ∨
    ((∃ s : ℕ, 0 < s ∧ s ≤ r ∧ x (p+(s:ℤ)) (4*G+r-s) = true) ∧
      ∃ q : ℤ, q ≤ p ∧ p+(r:ℤ) < q+2*(G:ℤ) ∧
        ∀ c < 2*G, x q c = true ∧ x q (c+6*G) = true) ∨
    (x (p+1) (2*G+r-1) = true ∧ x (p+1) (6*G+r-1) = true ∧
      x (p+(r:ℤ)) (8*G-r) = false ∧ x (p+(r:ℤ)) (4*G-r) = false ∧
      ∀ t : ℕ, 0 < t → t ≤ r → x (p+(t:ℤ)) (4*G+r-t) = true → False) := by
  by_cases h : ∃ s : ℕ, 2 ≤ s ∧ s ≤ 2*G+1 ∧ x (p+(s:ℤ)) (6*G+1-s) = true
  · obtain ⟨s,hs,hs',S6⟩ := h
    obtain ⟨q,rq,qs,e,F,L⟩ := cycle_power_dyadic_inner_offset_central_switch j x htight
      hexact hcover p G hG hg ih r hr hr' T4 miss s hs hs' S6
    exact Or.inl ⟨q,s,rq,qs,hs',e,S6,F,L⟩
  right
  have no := fun (s : ℕ) (a : 2 ≤ s) (b : s ≤ 2*G+1) (k : x (p+(s:ℤ)) (6*G+1-s) = true) =>
    h ⟨s,a,b,k⟩
  by_cases g : ∃ s : ℕ, 0 < s ∧ s ≤ 2*G ∧ x (p+(s:ℤ)) (6*G-s) = true
  · obtain ⟨s,hs,hs',S6⟩ := g
    exact Or.inl (cycle_power_dyadic_inner_offset_adjacent_switch j x htight hexact hcover p
      G hG hg ih r hr hr' T4 no s hs hs' S6).2
  exact Or.inr (cycle_power_dyadic_inner_offset_early_switch j x htight hexact hcover p G hG hg
    ih r hr hr' T4 miss no (fun t a b k => g ⟨t,a,b,k⟩))
