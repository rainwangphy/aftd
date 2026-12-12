import AFTD.Prelude
import AFTD.Kb.Tcs.LuSeqY
import AFTD.Kb.Tcs.LuSeqX

/-!
# lu_seq_Y_two_mul

Topic: graphs   Node: 943cd7921637

Provenance: helper lemma. arXiv:2612.15984 Section 3.2, Proof of Lemma 7

For a type R with addition, elements a, b in R, and any natural number k >= 1, lu_seq_Y a b (2 * k) = lu_seq_Y a b k ++ lu_seq_Y a b k.
-/

/-- Doubling recurrence Y_{2k} = Y_k ++ Y_k -/
theorem lu_seq_Y_two_mul {R : Type*} [Add R] (a b : R) (k : ℕ) (hk : 1 ≤ k) : lu_seq_Y a b (2 * k) = lu_seq_Y a b k ++ lu_seq_Y a b k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have h2k : 2 * (m + 1) = 2 * m + 2 := by omega
  unfold lu_seq_Y
  rw [h2k]
  rw [lu_seq_X.eq_def]
  dsimp
  have hmod : (2 * m + 2) % 2 = 0 := by omega
  have hdiv : (2 * m + 2) / 2 = m + 1 := by omega
  rw [if_pos hmod, hdiv]
  simp [List.append_assoc]
