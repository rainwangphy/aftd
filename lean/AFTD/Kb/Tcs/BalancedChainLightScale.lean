import AFTD.Prelude

/-!
# balanced_chain_light_scale

Topic: combinatorics   Node: 16d1255cfef2

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

For each fixed natural C some positive L satisfies 4C(2C(4L+1))² 15^L ≤ 16^L.
-/

set_option maxHeartbeats 1600000 in
theorem balanced_chain_light_scale (C : ℕ) :
    ∃ L : ℕ, 0 < L ∧ 4*(C*(2*(C*(4*L+1)))^2)*15^L ≤ 16^L := by
  let M := 400*C^3 + 1
  have mp : 0 < M := Nat.succ_pos _
  have lim := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (show (0 : ℝ) ≤ 15/16 by norm_num) (by norm_num)
  obtain ⟨t,ht⟩ := Filter.eventually_atTop.mp
    (lim.eventually (gt_mem_nhds (show (0 : ℝ) < 1/(M : ℝ) by positivity)))
  let L := t + 1
  have lp : 0 < L := Nat.succ_pos _
  have small : (L : ℝ)^2 * (15/16 : ℝ)^L < 1/(M : ℝ) := ht L (Nat.le_succ _)
  rw [div_pow, ← mul_div_assoc] at small
  have bound := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 16^L)
    (by positivity : (0 : ℝ) < M)).mp small
  have natBound : (L^2 * 15^L) * M ≤ 1 * 16^L := by
    exact_mod_cast bound.le
  refine ⟨L,lp,?_⟩
  have le : 4*L+1 ≤ 5*L := by omega
  calc
    _ ≤ 4*(C*(2*(C*(5*L)))^2)*15^L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)) 2)))
    _ = (L^2 * 15^L) * (400*C^3) := by ring
    _ ≤ (L^2 * 15^L) * M := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ ≤ 1 * 16^L := natBound
    _ = _ := one_mul _
