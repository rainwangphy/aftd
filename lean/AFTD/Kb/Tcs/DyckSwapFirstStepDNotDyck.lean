import AFTD.Prelude

/-!
# dyck_swap_first_step_D_not_dyck

Topic: combinatorics   Node: 44d602ce52ee

Provenance: helper lemma. scout/2612-13484-mixing-time-of-a-random-transpositions-chain-on-dyck-paths.md:956

For any Dyck word w and any position j > 0 carrying a down-step D, swapping the steps at positions 0 and j produces a word that is not a valid Dyck word.
-/

/-- Swapping coordinate 0 with a down-step at position j > 0 yields a list that is not a Dyck word. -/
theorem dyck_swap_first_step_D_not_dyck (w : DyckWord) (j : ℕ) (hj : 0 < j) (hjw : j < w.toList.length)
    (hjD : w.toList[j]? = some DyckStep.D) :
    let swap (l : List DyckStep) (i j : ℕ) : List DyckStep :=
      match l[i]?, l[j]? with
      | some a, some b => (l.set i b).set j a
      | _, _ => l
    let isDyck (l : List DyckStep) : Prop :=
      l.count DyckStep.U = l.count DyckStep.D ∧ ∀ k ≤ l.length, (l.take k).count DyckStep.D ≤ (l.take k).count DyckStep.U
    ¬ isDyck (swap w.toList 0 j) := by
  intro swap isDyck h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hj)
  rcases hw : w.toList with _ | ⟨s0, rest⟩
  · simp [hw] at hjw
  · rw [hw] at hjD h
    change rest[k]? = some DyckStep.D at hjD
    dsimp [swap] at h
    rw [hjD] at h
    change isDyck (DyckStep.D :: rest.set k s0) at h
    dsimp [isDyck] at h
    have h1le : 1 ≤ (DyckStep.D :: rest.set k s0).length := Nat.succ_le_succ (Nat.zero_le _)
    have hbad := h.2 1 h1le
    change 1 ≤ 0 at hbad
    revert hbad
    decide
