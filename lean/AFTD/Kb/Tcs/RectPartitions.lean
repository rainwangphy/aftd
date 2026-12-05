import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# rectPartitions

Topic: combinatorics   Node: bf01652393e5

Provenance: formalization of a published result. Source: arXiv:2612.01900 Section 1

For natural numbers k and L, rectPartitions k L is the Finset (Fin k → ℕ) of antitone functions λ : Fin k → ℕ such that λ i ≤ L for all i : Fin k.
-/

/-- The Finset of partitions whose Young diagrams fit inside a k by L rectangle, as antitone sequences in Fin k → ℕ bounded by L. -/
def rectPartitions (k L : ℕ) : Finset (Fin k → ℕ) := (Fintype.piFinset (fun _ => Finset.Iic L)).filter (fun lam => Antitone lam)
