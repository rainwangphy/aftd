import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules

/-!
# cycle_power_dyadic_inner_offset_double_early_pair

Topic: combinatorics   Node: 29161dc57a3f

Provenance: helper lemma. OP-205, RT-1, IN-2899 (arXiv:2610.15635). Helper for cycle_power_dyadic_inner_offset_outer_full_or_island in the count-free dyadic reduction of the cycle power problem.

Consider a tight integer Boolean class model of width 8G where G = 2^j ≥ 2, with exact dyadic ownership and coverage at all distances from 1 to 8G−1. Use coordinates relative to p. Take 2 ≤ r ≤ G with 4G+1 in the class at r. Suppose the class at 2G+1 has both outer quarters full and a class at t in (5G+1,6G+1] contains 8G+1 and 12G+1. For each k in [r,G+1] there is a root b in [2,k] containing k, 4G+k and 8G+1.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_inner_offset_double_early_pair (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ G)
    (T4 : x (p+(r:ℤ)) (4*G+1-r) = true)
    (B : ∀ c < 2*G, x (p+((2*G+1:ℕ):ℤ)) c = true ∧ x (p+((2*G+1:ℕ):ℤ)) (c+6*G) = true)
    (t : ℕ) (ht : 5*G+1 < t) (ht' : t ≤ 6*G+1)
    (t8 : x (p+(t:ℤ)) (8*G+1-t) = true)
    (t12 : x (p+(t:ℤ)) (12*G+1-t) = true)
    (k : ℕ) (hk : r ≤ k) (hk' : k ≤ G+1) :
    let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
    ∃ b, 2 ≤ b ∧ b ≤ k ∧ X b k ∧ X b (4*G+k) ∧ X b (8*G+1) := by
  obtain ⟨cov,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  have T8 := hH r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) T4
  obtain ⟨u,hu',hu0,u4,U8⟩ := cov (4*G+1) (8*G+k) (by omega) (by omega) (by omega)
  have hu : 2*G+k < u := by
    by_contra! h
    by_cases a : u ≤ 2*G+1
    · have U := hH u (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) u4
      have := oH u r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega)
        (by omega) u4 U T4 T8
      omega
    have U := lQ u (2*G+k) (8*G+k) (by omega) (by omega) (by omega) (by omega) U8
    have := oQ u (2*G+1) (2*G+k) (8*G+k) (by omega) (by omega) (by omega) (by omega)
      (by omega) U U8 (B _ (by omega)).1
      (by dsimp only; rw [show 8*G+k-(2*G+1)=k-1+6*G by omega]; exact (B _ (by omega)).2)
    omega
  have U4 := lH u (4*G+k) (8*G+k) (by omega) (by omega) (by omega) (by omega) U8
  obtain ⟨b,hb,hb',b4,b8⟩ := cov (4*G+k) (8*G+1) (by omega) (by omega) (by omega)
  by_cases aa : b ≤ k
  · have w := lH b k (4*G+k) (by omega) (by omega) (by omega) (by omega) b4
    exact ⟨b,by omega,aa,w,b4,b8⟩
  by_cases aa' : b ≤ 2*G+1
  · have w := hH b (4*G+k) (8*G+k) (by omega) (by omega) (by omega) (by omega) b4
    have := oH b u (4*G+k) (8*G+k) (by omega) (by omega) (by omega) (by omega) (by omega)
      b4 w U4 U8
    omega
  by_cases aa'' : b ≤ 4*G+1
  · have w := lH b (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) b8
    have := oH b r (4*G+1) (8*G+1) (by omega) (by omega) (by omega) (by omega) (by omega) w b8 T4 T8
    omega
  have w := hH b (8*G+1) (12*G+1) (by omega) (by omega) (by omega) (by omega) b8
  have := oH b t (8*G+1) (12*G+1) (by omega) (by omega) (by omega) (by omega)
    (by omega) b8 w t8 t12
  omega
