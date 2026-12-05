import AFTD.Prelude
import AFTD.Kb.Tcs.RectPartitions
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# rectPartitions_nonempty

Topic: combinatorics   Node: 81d56cb12c88

Provenance: helper lemma. folklore

For all natural numbers k and L, the Finset rectPartitions k L is nonempty.
-/

/-- The Finset of partitions in a k by L rectangle is nonempty. -/
theorem rectPartitions_nonempty (k L : ℕ) : (rectPartitions k L).Nonempty := by
  refine ⟨fun _ => 0, ?_⟩
  rw [rectPartitions, Finset.mem_filter, Fintype.mem_piFinset]
  simp [Antitone]
