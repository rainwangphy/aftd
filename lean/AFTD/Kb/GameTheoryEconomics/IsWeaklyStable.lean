import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ThreeSidedCyclicMarket
import AFTD.Kb.GameTheoryEconomics.ThreeSidedMatching
import AFTD.Kb.GameTheoryEconomics.IsBlockingTriple

/-!
# is_weakly_stable

Topic: matching_markets   Node: 4e950e4d67e5

Provenance: formalization of a published result. Source: arXiv:2612.06382 Section 1

A matching M is weakly stable in a three-sided cyclic market I if no triple (m, w, d) blocks M.
-/

/-- A matching M is weakly stable if no triple blocks it. -/
def is_weakly_stable {α : Type*} (I : ThreeSidedCyclicMarket α)
    (M : ThreeSidedMatching α) : Prop := ∀ m w d : α, ¬ is_blocking_triple I M m w d
