import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanNestedWitnessAreaBalance
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_witness_of_cumulative_areas

Topic: combinatorics   Node: c04b16faf97f

Provenance: helper lemma. OP-2872, arXiv:2612.03291, Section 7. Exact finite matching certificates using the difference of cumulative walk areas.

If A increases by the current height at every step, then a witness from s to t is equivalent to the height and time conditions and the equation A(t)−A(s)−(t−s)u(s)=−1.
-/

theorem recaman_witness_of_cumulative_areas {N : ℕ} (u A : Fin (N+1) → ℤ)
    (hA : ∀ i : Fin N, A i.succ = A i.castSucc + u i.castSucc)
    (s : Fin (N+1)) (t : Fin N) :
    finite_walk_witness u s t ↔ s < t.castSucc ∧ u t.castSucc = u s+1 ∧
      A t.castSucc-A s-((t.val:ℤ)-(s.val:ℤ))*u s = -1 := by
  have areaPrefix (x : Fin (N+1)) : A x = A 0 + ∑ z ∈ Finset.Ico 0 x, u z := by
    induction x using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hset : Finset.Ico (0 : Fin (N+1)) i.succ =
          insert i.castSucc (Finset.Ico 0 i.castSucc) := by
        ext z
        simp only [Finset.mem_Ico, Finset.mem_insert, Fin.zero_le, true_and, Fin.ext_iff]
        change z.val < i.val+1 ↔ z.val=i.val ∨ z.val< i.val
        omega
      rw [hA i, ih, hset, Finset.sum_insert (by simp)]
      ring
  have eq (lt : s < t.castSucc) :
      (∑ i ∈ Finset.Ico s t.castSucc, (u i-u s)) =
        A t.castSucc-A s-((t.val:ℤ)-(s.val:ℤ))*u s := by
    have split := recaman_nested_witness_area_balance_sum_Ico_split u (Fin.zero_le s) lt.le
    have hle : s.val ≤ t.val := lt.le
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Fin.card_Ico,
      Fin.val_castSucc, Nat.cast_sub hle]
    rw [areaPrefix t.castSucc, areaPrefix s]
    linarith
  unfold finite_walk_witness
  constructor
  · rintro ⟨hlt,hh,ha⟩
    exact ⟨hlt,hh, (eq hlt).symm.trans ha⟩
  · rintro ⟨hlt,hh,ha⟩
    exact ⟨hlt,hh, (eq hlt).trans ha⟩
