import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanWMax
import AFTD.Kb.Tcs.RecamanWitnessLengthModFour
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_w_max_zero_of_le_three

Topic: combinatorics   Node: 8e0059950e68

Provenance: helper lemma. scout/2612-03291-recam-an-s-sequence-at-high-altitude.md

For every natural number N ≤ 3, the maximum number of witnessed up-steps W_max(N) is zero, since every witness window has length at least 3.
-/

open Classical in
lemma recaman_w_max_zero_of_le_three_witness_empty (N : ℕ) (hN : N ≤ 3)
    (u : Fin (N + 1) → ℤ) (hu : finite_walk N u) :
    finite_walk_witnessed_up_steps u = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  rw [finite_walk_witnessed_up_steps, Finset.mem_filter] at ht
  rcases ht.2.2 with ⟨s, hw⟩
  have hmod := recaman_witness_length_mod_four N u hu s t hw
  have ht_lt : (t : ℕ) < N := t.isLt
  have : (t : ℕ) < 3 := by omega
  have : (s : ℕ) < (t : ℕ) := hw.1
  omega

/-- W_max(N) = 0 for all N ≤ 3. -/
theorem recaman_w_max_zero_of_le_three (N : ℕ) (hN : N ≤ 3) :
    recaman_w_max N = 0 := by
  have hle : recaman_w_max N ≤ 0 := by
    apply csSup_le
    · refine ⟨0, ?_⟩
      refine ⟨fun i => (i.val : ℤ), rfl, ?_, ?_⟩
      · intro t
        left
        simp [Fin.val_succ]
      · rw [recaman_w_max_zero_of_le_three_witness_empty N hN]
        · rfl
        · intro t
          left
          simp [Fin.val_succ]
    · rintro x ⟨u, h0, hu, rfl⟩
      rw [recaman_w_max_zero_of_le_three_witness_empty N hN u hu]
      rfl
  exact Nat.le_zero.mp hle
