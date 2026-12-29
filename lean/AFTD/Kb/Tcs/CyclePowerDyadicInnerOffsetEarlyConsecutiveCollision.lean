import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_inner_offset_early_consecutive_collision

Topic: combinatorics   Node: 3d088581bcf6

Provenance: helper lemma. OP-205, RT-1, IN-2899 (arXiv:2610.15635). Helper for cycle_power_dyadic_inner_offset_outer_full_or_island in the count-free dyadic reduction of the cycle power problem.

Consider a tight integer Boolean class model of width 8G where G = 2^j ≥ 2, with exact dyadic ownership and coverage at all distances from 1 to 8G−1. Use absolute coordinates. Suppose class q has both outer quarters full. Let k be a nonnegative integer with p+k and p+k+1 in its first quarter. A root p+b with b≤k<b+2G cannot contain both p+k and p+4G+k if the root p+k+1 contains offset 4G.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_inner_offset_early_consecutive_collision (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (q : ℤ) (F : ∀ c < 2*G, x q c = true ∧ x q (c+6*G) = true)
    (k : ℕ) (lq : q ≤ p+(k:ℤ)) (uq : p+(k:ℤ)+1 < q+2*(G:ℤ))
    (b : ℕ) (hb : b ≤ k) (hb' : k < b+2*G)
    (b1 : x (p+(b:ℤ)) (k-b) = true)
    (b5 : x (p+(b:ℤ)) (4*G+k-b) = true)
    (f5 : x (p+((k+1:ℕ):ℤ)) (4*G) = true) : False := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  have f0 : x (p+((k+1:ℕ):ℤ)) 0 = true := by
    have z := hexact 0 (by omega) (p+((k+1:ℕ):ℤ))
    simp at z
    exact z.1
  obtain ⟨a,ha,l,u⟩ := hcover (4*G+1) (by omega) (by omega) (p+(k:ℤ))
  let t := p+(k:ℤ)-(a:ℤ)
  have hp := cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega) (by omega) (x t) (htight t)
  rw [show j+2-1=j+1 by omega] at hp
  by_cases h : 2*G ≤ a
  · have w := (hp a (by omega)).2 (by omega) l
    have := rt1h_own (j+3) x hexact (j+2) (by omega) t (p+(b:ℤ)) a (a+2^(j+3)-2^(j+2)) (k-b) (4*G+k-b)
      (by omega) (by omega) rfl (by omega) (by unfold t; omega) l w b1 b5
    unfold t at this
    omega
  by_cases h' : a+1 < 2*G
  · have w := (hp (a+1) (by omega)).1 (by omega)
      (by rw [show a+1+2^(j+3)-2^(j+2)=a+(4*G+1) by omega]; exact u)
    have := rt1h_own (j+3) x hexact (j+2) (by omega) t (p+((k+1:ℕ):ℤ)) (a+1) (a+(4*G+1)) 0 (4*G)
      (by omega) (by omega) (by omega) (by omega) (by unfold t; omega) w u f0 f5
    unfold t at this
    omega
  have hq := cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega) (x t) (htight t)
  simp only [Nat.add_sub_cancel] at hq
  have w := (hq a (by omega)).2 (by omega) l
  let c := (p+(k:ℤ)-q).toNat
  have ec : q+(c:ℤ)=p+(k:ℤ) := by unfold c; omega
  have := rt1h_own (j+3) x hexact (j+1) (by omega) t q a (a+2^(j+3)-2^(j+1)) c (c+6*G)
    (by omega) (by omega) rfl (by omega) (by unfold t; omega) l w (F _ (by omega)).1 (F _ (by omega)).2
  unfold t at this
  omega
