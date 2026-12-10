import AFTD.Prelude

/-!
# dyck_swap_UUD_step1_D_not_dyck

Topic: combinatorics   Node: c2cfd65d52d2

Provenance: helper lemma. scout/2612-13484-mixing-time-of-a-random-transpositions-chain-on-dyck-paths.md:956

For any Dyck word w having an up-step at index 1 and a down-step at index 2, swapping index 1 with any down-step at index j ≥ 3 produces a word that is not a valid Dyck word, because the height at time 3 would become negative.
-/

/-- For a Dyck word with steps U, D at indices 1 and 2, swapping index 1 with a down-step at position j ≥ 3 produces an invalid Dyck word. -/
theorem dyck_swap_UUD_step1_D_not_dyck (w : DyckWord) (j : ℕ) (hj : 3 ≤ j) (hjw : j < w.toList.length)
    (h1 : w.toList[1]? = some DyckStep.U) (h2 : w.toList[2]? = some DyckStep.D)
    (hjD : w.toList[j]? = some DyckStep.D) :
    let swap (l : List DyckStep) (i j : ℕ) : List DyckStep :=
      match l[i]?, l[j]? with
      | some a, some b => (l.set i b).set j a
      | _, _ => l
    let isDyck (l : List DyckStep) : Prop :=
      l.count DyckStep.U = l.count DyckStep.D ∧ ∀ k ≤ l.length, (l.take k).count DyckStep.D ≤ (l.take k).count DyckStep.U
    ¬ isDyck (swap w.toList 1 j) := by
  intro swap isDyck h
  dsimp [swap] at h
  rw [h1, hjD] at h
  dsimp [isDyck] at h
  have hj3 : 3 < w.toList.length := hj.trans_lt hjw
  have hlen3 : 3 ≤ ((w.toList.set 1 DyckStep.D).set j DyckStep.U).length := by
    rw [List.length_set, List.length_set]
    exact hj.trans (le_of_lt hjw)
  have h3 := h.2 3 hlen3
  rw [List.take_set] at h3
  have htake_len : (List.take 3 (w.toList.set 1 DyckStep.D)).length ≤ j :=
    (List.length_take_le 3 _).trans hj
  rw [List.set_eq_of_length_le htake_len] at h3
  rcases hw : w.toList with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, rest⟩⟩⟩
  · simp [hw] at hj3
  · simp [hw] at hj3
  · simp [hw] at hj3
  · rw [hw] at h1 h2
    simp at h1 h2
    subst h1 h2
    have hle := w.count_D_le_count_U 1
    rw [hw] at hle
    cases s0 with
    | D =>
      change 1 ≤ 0 at hle
      revert hle
      decide
    | U =>
      rw [hw] at h3
      change 2 ≤ 1 at h3
      revert h3
      decide
