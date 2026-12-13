import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# circular_split_sides

Topic: combinatorics   Node: 8c219446b23d

Provenance: original. Related work: arXiv:2612.01710, A near-quadratic upper bound for 2-weakly compatible split systems

The family of split sides of Fin n representing the empty split and every circular split of Fin n in the standard cyclic ordering, normalized as the unique side omitting the label 0.
-/

/-- Sides of the empty and circular splits of Fin n omitting the distinguished label 0. -/
def circular_split_sides (n : ℕ) : Finset (Finset (Fin n)) := insert ∅ ((Finset.univ.filter (fun (p : Fin n × Fin n) => 0 < p.1.val ∧ p.1 ≤ p.2)).image (fun p => Finset.Icc p.1 p.2))
