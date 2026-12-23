import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsInducedMatching

/-!
# simple_graph_is_ruzsa_szemeredi

Topic: combinatorics   Node: 8208e2dfdf53

Provenance: formalization of a published result. Source: scout/2612-34390-ruzsa-szemer-edi-graphs-at-the-quarter-threshold.md:114

A simple graph G is an (r, t)-Ruzsa-Szemerédi graph if its edge set can be partitioned into t induced matchings of size r each, represented by an edge coloring c : G.edgeSet → Fin t whose color classes are all induced matchings of cardinality r.
-/

/-- An (r, t)-Ruzsa-Szemerédi graph is a simple graph whose edges can be partitioned into t induced matchings of size r each. -/
def simple_graph_is_ruzsa_szemeredi {V : Type*} (G : SimpleGraph V) (r t : ℕ) : Prop := ∃ c : G.edgeSet → Fin t,
    (∀ i : Fin t, simple_graph_is_induced_matching G {e | c e = i}) ∧
    (∀ i : Fin t, Set.ncard {e : G.edgeSet | c e = i} = r)
