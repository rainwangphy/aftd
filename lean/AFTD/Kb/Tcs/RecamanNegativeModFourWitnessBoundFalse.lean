import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_negative_mod_four_witness_bound_false

Topic: combinatorics   Node: 0ee8d013ce08

Provenance: helper lemma.

The witness-descent inequality becomes false if the exact area value -1 is weakened to any negative value, even when witness lengths remain congruent to 3 modulo 4.
-/

theorem recaman_negative_mod_four_witness_bound_false :
    ∃ (N : ℕ) (u : Fin (N+1) → ℤ) (S : Finset (Fin N)),
      u 0 = 0 ∧ finite_walk N u ∧
      (∀ t ∈ S, u t.succ = u t.castSucc + 1 ∧
        ∃ s : Fin (N+1), s < t.castSucc ∧ u t.castSucc = u s + 1 ∧
          (t.val - s.val) % 4 = 3 ∧
          (∑ i ∈ Finset.Ico s t.castSucc, (u i - u s)) ≤ -1) ∧
      (finite_walk_down_steps u).card < S.card := by
  let u : Fin 18 → ℤ := ![0,-1,0,1,2,1,0,-1,-2,-1,0,1,2,3,2,3,4,5]
  refine ⟨17, u, {3,10,11,12,14,15,16}, ?_, ?_, ?_, ?_⟩
  · decide
  · intro t
    fin_cases t <;> decide
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, 0, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, 7, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, 0, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, 5, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, 3, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, 4, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, 13, by decide, by decide, by decide, by decide⟩
  · have hd : finite_walk_down_steps u = {0,4,5,6,7,13} := by
      ext t
      simp only [finite_walk_down_steps, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases t <;> decide
    rw [hd]
    decide
