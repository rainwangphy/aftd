import AFTD.Prelude
import AFTD.Kb.Tcs.CompleteIrregulatorFeasible
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# complete_irregulator_two_coordinates

Topic: graphs   Node: 1e8c48c6d8d7

Provenance: original. Related work: OP-4228, arXiv:2612.33060, equations (4) and (5) and Section 8. Replace the unrestricted partition search by a single quadratic inequality.

For all natural numbers t, D and q, weight q is feasible in the complete graph edge irregulator sequence problem if and only if some natural v with 2v ≤ q satisfies tD + q + 2tv + 4v² ≤ 2tq + 2qv.
-/

theorem complete_irregulator_two_coordinates (t D q : ℕ) :
    complete_irregulator_feasible t D q ↔
      ∃ v : ℕ, 2 * v ≤ q ∧ t * D + q + 2 * t * v + 4 * v ^ 2 ≤ 2 * t * q + 2 * q * v := by
  constructor
  · rintro ⟨x,y,N,u,hq,hf⟩
    let z := ∑ j ∈ Finset.range N, u j
    have hw : x + 2*y + 3*z ≤ q := by
      rw [hq]
      apply Nat.add_le_add_left
      unfold z
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (by omega)
    refine ⟨y+z, by omega, ?_⟩
    have hf' : t * D + q + x ^ 2 + y ^ 2 ≤ 2 * t * (x + y + z) + (x + y + z) ^ 2 :=
      le_trans (Nat.le_add_right _ _) hf
    nlinarith only [hf', Nat.mul_le_mul_left (2*t + 2*(y+z)) hw, Nat.zero_le (z^2), Nat.zero_le (t*z)]
  · rintro ⟨v,hv,h⟩
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hv
    subst q
    refine ⟨x,v,0,fun _ => 0, ?_, ?_⟩
    · simp [add_comm]
    · simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      nlinarith only [h]
