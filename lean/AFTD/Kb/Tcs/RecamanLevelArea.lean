import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_level_area

Topic: combinatorics   Node: 2c97f48cb174

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The cumulative height label is from the source.

The cumulative area through positions strictly before a given time, relative to a fixed integer height.
-/

def recaman_level_area {N : ℕ} (u : Fin (N+1) → ℤ) (r : ℤ) (i : Fin (N+1)) : ℤ :=
  ∑ j ∈ Finset.Ico 0 i, (u j - r)
