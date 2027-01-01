import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjection
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetAdjacentSwitch
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjectionMiddleFull

/-!
# cycle_power_dyadic_inner_offset_missing_band_owner

Topic: combinatorics   Node: 2be0b6ea7fac

Provenance: helper lemma. OP-205, RT-1, IN-3458 (arXiv:2610.15635). Helper for cycle_power_dyadic_inner_offset_outer_full_or_island in the count-free dyadic reduction of the cycle power problem.

Consider a tight integer Boolean class model of width 8G where G = 2^j ≥ 2, with exact dyadic ownership and coverage at all distances from 1 to 8G−1. Use coordinates relative to p. Assume that at width 4G if j ≥ 2 every class meeting the middle half of any such model contains both outer quarters or consists of the two outer eighths and the central quarter. Assume 2≤r≤G with vertex 4G+1 in class r, and that every root in [2,G+1] misses an offset of its two outer eighths. There is exactly one z in [G+2,2G+1] with both outer eighths full. Its class contains the entire interval [2G+1,3G+1] and the vertices 8G+1 and 9G+1.
-/

set_option maxHeartbeats 1400000

theorem cycle_power_dyadic_inner_offset_missing_band_owner (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (band : ∀ s : ℕ, 2 ≤ s → s ≤ G+1 →
      ¬ ∀ c < G, x (p+(s:ℤ)) c = true ∧ x (p+(s:ℤ)) (c+7*G) = true) :
    ∃ z : ℕ, G+2 ≤ z ∧ z ≤ 2*G+1 ∧
      (∀ c < G, x (p+(z:ℤ)) c = true ∧ x (p+(z:ℤ)) (c+7*G) = true) ∧
      x (p+(z:ℤ)) (8*G+1-z) = true ∧ x (p+(z:ℤ)) (9*G+1-z) = true ∧
      (∀ w : ℕ, 2*G+1 ≤ w → w ≤ 3*G+1 → x (p+(z:ℤ)) (w-z) = true) ∧
      (∀ s : ℕ, G+2 ≤ s → s ≤ 2*G+1 →
        (∀ c < G, x (p+(s:ℤ)) c = true ∧ x (p+(s:ℤ)) (c+7*G) = true) → s=z) := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have hj : 1 ≤ j := by
    by_contra! h
    rw [show j=0 by omega] at hG
    norm_num at hG
    omega
  let X := fun s v : ℕ => x (p + (s : ℤ)) (v-s) = true
  obtain ⟨cov,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,_⟩ := sc (2*G) (by omega)
  have T8 := hH r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) T4
  have high := cycle_power_dyadic_projected_high_anchor j x htight hexact hcover p G hG hg ih
  have get (w : ℕ) (lo : 2*G+2 ≤ w) (hi : w ≤ 3*G+1) :
      ∃ s : ℕ, G+2 ≤ s ∧ s ≤ 2*G+1 ∧ X s w ∧ X s (8*G+1) := by
    obtain ⟨s,a,b,u,v⟩ := cov w (8*G+1) (by omega) (by omega) (by omega)
    have lower : G+2 ≤ s := by
      by_contra! h
      apply band s (by omega) (by omega)
      by_cases k : w < s+2*G
      · have y : cycle_power_dyadic_outer_projection (j+3) (j+1) (x (p+(s:ℤ))) (w-s) = true := by
          simpa only [cycle_power_dyadic_outer_projection,if_pos (show w-s < 2^(j+1) by omega)] using u
        have F := cycle_power_dyadic_outer_projection_middle_full j x htight hexact hcover ih hj
          (p+(s:ℤ)) (w-s) (by omega) (by omega) y
        rwa [← hG] at F
      have h' := hH s w (w+4*G) (by omega) (by omega) (by omega) (by omega) u
      exact (high s (w+4*G) (by omega) (by omega) h').1
    have upper : s ≤ 2*G+1 := by
      by_contra! h
      have w' := lH s (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) v
      have := oH s r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega)
        (by omega) w' v T4 T8
      omega
    exact ⟨s,lower,upper,u,v⟩
  obtain ⟨z,lo,hi,u,v⟩ := get (3*G+1) (by omega) le_rfl
  obtain ⟨F,L,R⟩ := high z (8*G+1) (by omega) (by omega) v
  have uniq (s : ℕ) (hs : G+2 ≤ s) (hs' : s ≤ 2*G+1)
      (A : ∀ c < G, x (p+(s:ℤ)) c = true ∧ x (p+(s:ℤ)) (c+7*G) = true) : s=z := by
    rcases lt_trichotomy s z with a|a|a
    · exact (L s z a le_rfl (by omega) (A (z-s) (by omega)).1).elim
    · exact a
    · have h := (A 0 (by omega)).2
      rw [zero_add] at h
      apply (R s (s+7*G) a le_rfl (by omega) ?_).elim
      simpa only [Nat.add_sub_cancel_left] using h
  refine ⟨z,lo,hi,F,v,hQ z (3*G+1) (9*G+1) (by omega) (by omega) (by omega) (by omega) u,?_,uniq⟩
  intro w a b
  by_cases c : w = 2*G+1
  · subst w
    exact lQ z (2*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) v
  obtain ⟨s,hs,hs',sw,sv⟩ := get w (by omega) b
  have e := uniq s hs hs' (high s (8*G+1) (by omega) (by omega) sv).1
  subst s
  exact sw
