import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetLateSwitchOrCentral
import AFTD.Kb.Tcs.CyclePowerDyadicInnerOffsetLateSwitchEarlyIntervals
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandBlockNeighbourhoodThreeOfOuterFull

/-!
# cycle_power_dyadic_inner_offset_central_or_missing_band

Topic: combinatorics   Node: 77060f4104bd

Provenance: helper lemma. OP-205, RT-1, IN-2899 (arXiv:2610.15635). Helper for cycle_power_dyadic_inner_offset_outer_full_or_island in the count-free dyadic reduction of the cycle power problem.

Consider a tight integer Boolean class model of width 8G where G = 2^j ≥ 2, with exact dyadic ownership and coverage at all distances from 1 to 8G−1. Use coordinates relative to p. Assume that at width 4G if j ≥ 2 every class meeting the middle half of any such model contains both outer quarters or consists of the two outer eighths and the central quarter. Assume 2≤r≤G with 4G+1 in class r and some outer eighth offset missing there. Either a root in [2,2G+1] contains 6G+1, or all the following hold. Every root in [2,G+1] misses an outer eighth offset. For some G+1<m≤2G, both outer quarters are full at m−2G and no t in [2,m] contains 4G+m. For each r≤k≤G+1 a root in [2,r] contains the entire interval [r,k] and the vertices 4G+k and 8G+1.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_inner_offset_central_or_missing_band (j : ℕ) (x : ℤ → ℕ → Bool)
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
      ((∀ s : ℕ, 2 ≤ s → s ≤ G+1 →
        ¬ ∀ c < G, x (p+(s:ℤ)) c = true ∧ x (p+(s:ℤ)) (c+7*G) = true) ∧
      ∃ m : ℕ, G+1 < m ∧ m ≤ 2*G ∧
        (∀ c < 2*G, x (p+(m:ℤ)-2*(G:ℤ)) c = true ∧
          x (p+(m:ℤ)-2*(G:ℤ)) (c+6*G) = true) ∧
        (∀ t : ℕ, 2 ≤ t → t ≤ m → x (p+(t:ℤ)) (4*G+m-t) = true → False) ∧
        ∀ k : ℕ, r ≤ k → k ≤ G+1 → ∃ b : ℕ, 2 ≤ b ∧ b ≤ r ∧
          x (p+(b:ℤ)) (4*G+k-b) = true ∧ x (p+(b:ℤ)) (8*G+1-b) = true ∧
          ∀ v : ℕ, r ≤ v → v ≤ k → x (p+(b:ℤ)) (v-b) = true) := by
  by_cases central : ∃ s : ℕ, 2 ≤ s ∧ s ≤ 2*G+1 ∧ x (p+(s:ℤ)) (6*G+1-s) = true
  · exact Or.inl central
  have no := fun (s : ℕ) (a : 2 ≤ s) (b : s ≤ 2*G+1) (z : x (p+(s:ℤ)) (6*G+1-s) = true) =>
    central ⟨s,a,b,z⟩
  obtain ⟨m,hm,hm',F,stop⟩ := (cycle_power_dyadic_inner_offset_late_switch_or_central
    j x htight hexact hcover p G hG hg ih r hr hr' T4 miss).resolve_left central
  have early := cycle_power_dyadic_inner_offset_late_switch_early_intervals
    j x htight hexact hcover p G hG hg ih r hr hr' T4 no m hm hm' F
  refine Or.inr ⟨?_,m,hm,hm',F,stop,early⟩
  intro s hs hs' A
  have A' : ∀ c < 2^(j+3), c < 2^j ∨ 7*2^j ≤ c → x (p+(s:ℤ)) c = true := by
    have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
    intro c hc h
    rcases h with h|h
    · exact (A c (by omega)).1
    have y := (A (c-7*G) (by omega)).2
    rwa [Nat.sub_add_cancel (by omega : 7*G ≤ c)] at y
  obtain ⟨R,L⟩ := rt1f_anchor j x htight hexact (p+(s:ℤ)) A'
  rcases lt_trichotomy s r with l|e|l
  · obtain ⟨_,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
    obtain ⟨_,hH,_⟩ := sc (4*G) (by omega)
    have T8 := hH r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) T4
    have z := R (r-s) (by omega) (by omega) (8*G+1-r) (by omega) (by omega)
    rw [show p+(s:ℤ)+((r-s:ℕ):ℤ)=p+(r:ℤ) by omega] at z
    exact Bool.false_ne_true (z.symm.trans T8)
  · exact miss (by rwa [← e])
  obtain ⟨b,hb,hb',_,_,I⟩ := early (G+1) (by omega) le_rfl
  have z := L (s-b) (by omega) (by omega) (G+1-b) (by omega) (by omega)
  rw [show p+(s:ℤ)-((s-b:ℕ):ℤ)=p+(b:ℤ) by omega] at z
  exact Bool.false_ne_true (z.symm.trans (I (G+1) (by omega) le_rfl))
