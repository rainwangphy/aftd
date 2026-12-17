import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTourDiffLattice
import AFTD.Kb.Tcs.QuarticCycleSpace

/-!
# quarticCycleQuotient

Topic: graphs   Node: cae5c5d4d16e

Provenance: formalization of a published result. Source: knowledgebase

For a finite type I with decidable equality and a simple graph G on I with decidable adjacency, quarticCycleQuotient G is the additive quotient group of the integer cycle space quarticCycleSpace G by the tour difference lattice quarticTourDiffLattice G, viewed as an additive subgroup of quarticCycleSpace G via addSubgroupOf.
-/

open scoped Classical in
/-- The quotient group L/D of the integer cycle space L by the tour difference lattice D. -/
noncomputable abbrev quarticCycleQuotient {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] : Type _ := ↥(quarticCycleSpace G) ⧸ (quarticTourDiffLattice G).addSubgroupOf (quarticCycleSpace G)
