import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphAlgebraicConnectivity
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation

/-!
# cycle_shortcut_max_ac

Topic: graphs   Node: 94021f57e5dd

Provenance: formalization of a published result. Source: scout/2612-13631-asymptotically-optimal-edge-placement-for-algebraic-connect.md

The maximum algebraic connectivity a_k(n) of the simple cycle C_n augmented by 2k-2 distinct unit-weight nonedges.
-/

/-- Maximum algebraic connectivity of the n-cycle augmented by 2k-2 nonedges. -/
noncomputable def cycle_shortcut_max_ac (n k : ℕ) : ℝ := sSup { simple_graph_algebraic_connectivity (SimpleGraph.cycleGraph n ⊔ SimpleGraph.fromEdgeSet F) | (F : Finset (Sym2 (Fin n))) (_ : F.card = 2 * k - 2) (_ : (F : Set (Sym2 (Fin n))) ⊆ (SimpleGraph.cycleGraph n)ᶜ.edgeSet) }
