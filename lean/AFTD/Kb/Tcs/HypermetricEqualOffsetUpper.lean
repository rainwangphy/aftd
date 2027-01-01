import AFTD.Prelude
import AFTD.Kb.Tcs.IsPosLorentzian
import AFTD.Kb.Tcs.HypermetricRatio
import AFTD.Kb.Tcs.HypermetricSignedCard
import AFTD.Kb.Tcs.HypermetricUnitOffsetBound

/-!
# hypermetric_equal_offset_upper

Topic: combinatorics   Node: 05e0f566db78

Provenance: original. Related work: OP-4383, arXiv:2612.38194, Conjecture 1.6 in the unit case with equal normalized negative diagonals at one positive anchor. No rank restriction.

Let s ≥ 1 be natural and P a positive Lorentzian matrix on Fin (2s+1). Let c be any real number and suppose Pᵢᵢ/P₀ᵢ²=c for all i with index greater than s. Then the hypermetric ratio for hᵢ=1 at indices 0 through s and −1 elsewhere is at most 2ˢ.
-/

open Finset in
theorem hypermetric_equal_offset_upper (s : ℕ) (hs : 1 ≤ s)
    (P : Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) ℝ) (hP : is_pos_lorentzian P)
    (c : ℝ) (hc : ∀ i : Fin (2 * s + 1), s < i.val → P i i / (P 0 i)^2 = c) :
    let h : Fin (2 * s + 1) → ℤ := fun i => if i.val ≤ s then 1 else -1
    hypermetric_ratio P h ≤ 2^s := by
  intro h
  let N : Finset (Fin (2*s)) := univ.filter fun i => s ≤ i.val
  let q : Fin (2*s) → ℝ := fun i => P i.succ i.succ / (P 0 i.succ)^2
  have he (i) (hi : i ∈ N) : q i = c := hc i.succ (Nat.lt_succ_of_le (mem_filter.mp hi).2)
  have b := hypermetric_unit_offset_bound s hs P hP
  change 2 * Real.log (hypermetric_ratio P h) - 2 * s * Real.log 2 ≤
    (∑ j ∈ N, ∑ k ∈ N, Real.log (q j + q k)) / s - ∑ j ∈ N, Real.log (2 * q j) at b
  have t : (∑ j ∈ N, ∑ k ∈ N, Real.log (q j + q k)) =
      (N.card:ℝ)*(∑ j ∈ N, Real.log (2 * q j)) := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => by
      calc
        _ = ∑ _k ∈ N, Real.log (2*q j) := sum_congr rfl fun k hk => by
          rw [he j hj,he k hk,two_mul]
        _ = _ := by simp
  have cnt : N.card = s := (hypermetric_signed_card s).1
  have sp : (s:ℝ) ≠ 0 := by positivity
  rw [t,cnt,mul_div_cancel_left₀ _ sp,sub_self] at b
  by_cases hp : 0 < hypermetric_ratio P h
  · apply (Real.log_le_log_iff hp (by positivity : (0:ℝ)<2^s)).mp
    rw [Real.log_pow]
    linarith only [b]
  · exact (not_lt.mp hp).trans (by positivity)
