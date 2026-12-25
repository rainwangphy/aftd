import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphHasRainbowIndepSet

/-!
# rainbow_indep_guaranteed

Topic: graphs   Node: a5b85b104625

Provenance: formalization of a published result. Source: arXiv:2612.38967, Rainbow Independent Sets in Cycles and Graphs of Maximum Degree Two, Section 3

An integer N guarantees a rainbow independent set of size m for parameters k and n if every family of N independent sets of size n in any finite simple graph of maximum degree at most k has a rainbow independent set of size m.
-/

/-- A number of sets N guarantees a rainbow independent set of size m for parameters k and n. -/
def rainbow_indep_guaranteed (k n m N : ℕ) : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ k →
    ∀ (I : Fin N → Finset V),
      (∀ i, G.IsNIndepSet n (I i)) →
      simple_graph_has_rainbow_indep_set G (fun i => (I i : Set V)) m
