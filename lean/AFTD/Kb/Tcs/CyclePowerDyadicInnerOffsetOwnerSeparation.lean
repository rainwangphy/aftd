import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassMovingCoverConclusion

/-!
# cycle_power_dyadic_inner_offset_owner_separation

Topic: combinatorics   Node: 397297ab154d

Provenance: helper lemma. OP-205, RT-1, IN-2899 (arXiv:2610.15635). Helper for cycle_power_dyadic_inner_offset_outer_full_or_island in the count-free dyadic reduction of the cycle power problem.

Consider a tight integer Boolean class model of width 8G where G = 2^j ≥ 2, with exact dyadic ownership and coverage at all distances from 1 to 8G−1. Use coordinates relative to p. Assume that at width 4G if j ≥ 2 every class meeting the middle half of any such model contains both outer quarters or consists of the two outer eighths and the central quarter. For 2 ≤ r ≤ G+1, suppose a class rooted at u in (2G+r,4G+1] contains 4G+r. Then no class at s in (4G+1,4G+r] can contain both 6G+1 and 8G+1.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_inner_offset_owner_separation (j : ℕ) (x : ℤ → ℕ → Bool)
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
    (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ G+1)
    (u : ℕ) (hu : 2*G+r < u) (hu' : u ≤ 4*G+1)
    (U4 : x (p+(u:ℤ)) (4*G+r-u) = true)
    (s : ℕ) (hs : 4*G+1 < s) (hs' : s ≤ 4*G+r)
    (S6 : x (p+(s:ℤ)) (6*G+1-s) = true)
    (S8 : x (p+(s:ℤ)) (8*G+1-s) = true) : False := by
  obtain ⟨cov,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  have S12 := hH s (8*G+1) (12*G+1) (by omega) (by omega) (by omega) (by omega) S8
  have A := cycle_power_dyadic_full_class_projected_anchor j x htight hexact hcover p ih
    G hG hg s (6*G+1) (by omega) (by omega) S6
  by_cases b : u ≤ 3*G+r
  swap
  · exact A.2 u (4*G+r) (by omega) (by omega) (by omega) U4
  obtain ⟨d,hd,hd',d6,d12⟩ := cov (6*G+r) (12*G+1) (by omega) (by omega) (by omega)
  have lim : d ≤ 4*G+r := by
    by_cases a : 6*G+1 < d
    · have w := lH d (8*G+1) (12*G+1) (by omega) (by omega) (by omega) (by omega) d12
      have := oH d s (8*G+1) (12*G+1) (by omega) (by omega) (by omega) (by omega) (by omega)
        w d12 S8 S12
      omega
    by_cases a' : 5*G+1 < d
    · have w := lQ d (6*G+1) (12*G+1) (by omega) (by omega) (by omega) (by omega) d12
      have := oQ d s (6*G+1) (12*G+1) (by omega) (by omega) (by omega) (by omega) (by omega)
        w d12 S6 S12
      omega
    by_contra! h
    have L := (cycle_power_dyadic_full_class_projected_anchor j x htight hexact hcover p ih
      G hG hg d (6*G+r) (by omega) (by omega) d6).2
    exact L s d (by omega) (by omega) (by omega) (A.1 d (by omega) (by omega))
  have w := hH d (6*G+r) (10*G+r) (by omega) (by omega) (by omega) (by omega) d6
  have y := lQ d (4*G+r) (10*G+r) (by omega) (by omega) (by omega) (by omega) w
  have a := hQ u (4*G+r) (10*G+r) (by omega) (by omega) (by omega) (by omega) U4
  have := oQ u d (4*G+r) (10*G+r) (by omega) (by omega) (by omega) (by omega)
    (by omega) U4 a y w
  omega
