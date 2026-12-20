import AFTD.Prelude
import AFTD.Kb.Tcs.PermPatternAvoids
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# not_perm_pattern_avoids_self

Topic: combinatorics   Node: 6db873f5f97f

Provenance: helper lemma. arXiv:2612.26975

Every permutation p of Fin k contains itself, and therefore does not avoid p.
-/

/-- Every permutation contains itself, so it does not avoid itself. -/
theorem not_perm_pattern_avoids_self {k : ℕ} (p : Equiv.Perm (Fin k)) : ¬ perm_pattern_avoids p p := by
  intro h
  apply h
  exact ⟨id, strictMono_id, fun _ _ => Iff.rfl⟩
