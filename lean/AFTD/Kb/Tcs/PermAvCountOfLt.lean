import AFTD.Prelude
import AFTD.Kb.Tcs.PermAvCount
import AFTD.Kb.Tcs.PermPatternAvoidsOfLt
import AFTD.Kb.Tcs.PermPatternAvoids

/-!
# perm_av_count_of_lt

Topic: combinatorics   Node: b8fb5f780395

Provenance: helper lemma. arXiv:2612.26975

If n < k, the number of permutations of Fin n avoiding a pattern p of Fin k equals n factorial.
-/

/-- If n < k, the number of permutations of length n avoiding pattern p of length k is n!. -/
theorem perm_av_count_of_lt {k n : ℕ} (h : n < k) (p : Equiv.Perm (Fin k)) : perm_av_count p n = n.factorial := by
  unfold perm_av_count
  have h_avoids (σ : Equiv.Perm (Fin n)) : perm_pattern_avoids σ p := perm_pattern_avoids_of_lt h σ p
  simp [h_avoids, Fintype.card_perm, Fintype.card_fin]
