import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_immediate_descent_is_free

Topic: combinatorics   Node: 57fe9c49140b

Provenance: helper lemma. arXiv:2612.03291, Conjecture 7.3

If the step immediately before a target is down, it is an eligible band-one descent and cannot be used by any earlier witness assigned to an earlier descent. Thus the target has a free descent immediately.
-/

theorem recaman_immediate_descent_is_free
    (N : ℕ) (u : Fin (N+1) → ℤ) (t j : Fin N)
    (hnext : j.val + 1 = t.val) (hj : j ∈ finite_walk_down_steps u)
    (f : Fin N → Fin N)
    (hf : ∀ i ∈ (finite_walk_witnessed_up_steps u).filter (fun i => i < t), f i < i) :
    j ∈ finite_walk_down_steps u ∧ j < t ∧
      |u j.castSucc - u t.castSucc| ≤ (1 : ℤ) ∧
      (∀ s : Fin (N+1), finite_walk_witness u s t → s ≤ j.castSucc) ∧
      ∀ i ∈ (finite_walk_witnessed_up_steps u).filter (fun i => i < t), f i ≠ j := by
  refine ⟨hj, ?_, ?_, ?_, ?_⟩
  · exact Fin.lt_def.2 (by omega)
  · have ht : t.castSucc = j.succ := by
      ext
      simp [hnext]
    have hj_step : u j.succ = u j.castSucc - 1 := by
      simp [finite_walk_down_steps] at hj
      exact hj
    rw [ht, hj_step]
    ring_nf
    norm_num
  · intro s hs
    have hslt : s < t.castSucc := hs.1
    have : s.val < t.castSucc.val := hslt
    have : t.castSucc.val = t.val := rfl
    have : j.castSucc.val = j.val := rfl
    exact Fin.le_def.2 (by omega)
  · intro i hi heq
    have hlt : f i < i := hf i hi
    have hi_lt : i < t := (Finset.mem_filter.mp hi).2
    have : (f i).val < i.val := hlt
    have : i.val < t.val := hi_lt
    have : (f i).val = j.val := congrArg Fin.val heq
    omega
