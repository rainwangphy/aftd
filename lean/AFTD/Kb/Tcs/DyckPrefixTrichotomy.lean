import AFTD.Prelude

/-!
# dyck_prefix_trichotomy

Topic: combinatorics   Node: eb25cafb7cf4

Provenance: helper lemma. scout/2612-13484-mixing-time-of-a-random-transpositions-chain-on-dyck-paths.md:956

For every natural number n ≥ 2 and every Dyck word w of semilength n, the pair of steps at indices 1 and 2 is either (U, U), (U, D), or (D, U). In particular, the pair cannot be (D, D).
-/

/-- Prefix trichotomy: for any Dyck word of semilength n ≥ 2, the steps at 0-indexed positions 1 and 2 are either (U, U), (U, D), or (D, U). -/
theorem dyck_prefix_trichotomy (n : ℕ) (hn : 2 ≤ n) (w : DyckWord) (hw : w.semilength = n) :
    (w.toList[1]? = some DyckStep.U ∧ w.toList[2]? = some DyckStep.U) ∨
    (w.toList[1]? = some DyckStep.U ∧ w.toList[2]? = some DyckStep.D) ∨
    (w.toList[1]? = some DyckStep.D ∧ w.toList[2]? = some DyckStep.U) := by
  have hlen : 4 ≤ w.toList.length := by
    rw [← w.two_mul_semilength_eq_length, hw]
    omega
  rcases hw_list : w.toList with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, rest⟩⟩⟩
  · simp [hw_list] at hlen
  · simp [hw_list] at hlen
  · simp [hw_list] at hlen
  · cases s1 <;> cases s2
    · left
      exact ⟨rfl, rfl⟩
    · right; left
      exact ⟨rfl, rfl⟩
    · right; right
      exact ⟨rfl, rfl⟩
    · exfalso
      have htake1 := w.count_D_le_count_U 1
      have htake3 := w.count_D_le_count_U 3
      rw [hw_list] at htake1 htake3
      cases s0
      · change ([DyckStep.U, DyckStep.D, DyckStep.D] : List DyckStep).count DyckStep.D ≤
          ([DyckStep.U, DyckStep.D, DyckStep.D] : List DyckStep).count DyckStep.U at htake3
        revert htake3
        decide
      · change ([DyckStep.D] : List DyckStep).count DyckStep.D ≤
          ([DyckStep.D] : List DyckStep).count DyckStep.U at htake1
        revert htake1
        decide
