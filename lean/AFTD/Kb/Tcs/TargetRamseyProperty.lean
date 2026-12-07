import AFTD.Prelude
import AFTD.Kb.Tcs.MonoColorSubgraph

/-!
# target_ramsey_property

Topic: combinatorics   Node: 331e242182bc

Provenance: formalization of a published result. Source: arXiv:2612.02508 Definition 1.1 (Smallest Counterexamples for Target Ramsey Numbers)

For a simple graph G on vertex type V and a natural number n, target_ramsey_property G n asserts that every 2-edge-coloring of the complete graph on Fin n contains a Ramsey chain with target G: a sequence H of subgraphs of Fin n indexed by Fin (Nat.card G.edgeSet) such that each H i is monochromatic in some color, has exactly (i : ℕ) + 1 edges, the graphs H i are pairwise edge-disjoint, H i is isomorphic to a subgraph of H (i + 1) for each i with i + 1 < Nat.card G.edgeSet, and G is isomorphic to a subgraph of the terminal graph H (Nat.card G.edgeSet - 1) whenever G has at least one edge.
-/

/-- The target Ramsey property: every 2-edge-coloring of K_n contains a Ramsey chain with target G. -/
def target_ramsey_property {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ c : (⊤ : SimpleGraph (Fin n)).edgeSet → Fin 2,
    ∃ H : Fin (Nat.card G.edgeSet) → SimpleGraph (Fin n),
      (∀ i : Fin (Nat.card G.edgeSet), ∃ col : Fin 2, H i ≤ mono_color_subgraph ⊤ c col) ∧
      (∀ i : Fin (Nat.card G.edgeSet), Nat.card (H i).edgeSet = (i : ℕ) + 1) ∧
      (∀ i j : Fin (Nat.card G.edgeSet), i ≠ j → Disjoint (H i) (H j)) ∧
      (∀ (i : Fin (Nat.card G.edgeSet)) (hi : (i : ℕ) + 1 < Nat.card G.edgeSet),
        SimpleGraph.IsContained (H i) (H ⟨(i : ℕ) + 1, hi⟩)) ∧
      (∀ (h : 0 < Nat.card G.edgeSet),
        SimpleGraph.IsContained G (H ⟨Nat.card G.edgeSet - 1, Nat.sub_lt h Nat.one_pos⟩))
