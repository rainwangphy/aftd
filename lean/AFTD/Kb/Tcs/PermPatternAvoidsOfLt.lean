import AFTD.Prelude
import AFTD.Kb.Tcs.PermPatternAvoids
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.PermPatternContains

/-!
# perm_pattern_avoids_of_lt

Topic: combinatorics   Node: c736da88f925

Provenance: helper lemma. arXiv:2612.26975

If n < k, every permutation σ of Fin n avoids any pattern p of Fin k.
-/

/-- If n < k, any permutation of length n avoids any pattern of length k. -/
theorem perm_pattern_avoids_of_lt {k n : ℕ} (h : n < k) (σ : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin k)) : perm_pattern_avoids σ p := by
  intro ⟨f, hf, _⟩
  have := Fintype.card_le_of_injective f hf.injective
  simp only [Fintype.card_fin] at this
  omega
