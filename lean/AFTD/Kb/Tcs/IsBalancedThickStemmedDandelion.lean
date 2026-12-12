import AFTD.Prelude

/-!
# is_balanced_thick_stemmed_dandelion

Topic: graphs   Node: 5f4b9a9345e6

Provenance: formalization of a published result. Source: arXiv:2612.17055 Section 1 and Section 4

A finite simple graph G is a balanced thick-stemmed dandelion with parameter k ≥ 1 if its vertex set is partitioned into four cells V1, {a}, V3, {b} of sizes k, 1, k, 1 respectively, such that every vertex in V1 is adjacent to a, every vertex in V3 is adjacent to both a and b, a is not adjacent to b, no vertex in V1 is adjacent to any vertex in V3, and no vertex in V1 is adjacent to b.
-/

/-- A graph is a balanced thick-stemmed dandelion with parameter k ≥ 1 if its vertex set is partitioned into cells of sizes k, 1, k, 1 along a path structure. -/
def is_balanced_thick_stemmed_dandelion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : Prop := 1 ≤ k ∧
  ∃ (V1 V3 : Finset V) (a b : V),
    V1.card = k ∧
    V3.card = k ∧
    a ∉ V1 ∧ a ∉ V3 ∧ b ∉ V1 ∧ b ∉ V3 ∧ a ≠ b ∧
    Disjoint V1 V3 ∧
    Finset.univ = V1 ∪ {a} ∪ V3 ∪ {b} ∧
    (∀ x ∈ V1, G.Adj x a) ∧
    (∀ y ∈ V3, G.Adj y a) ∧
    (∀ y ∈ V3, G.Adj y b) ∧
    ¬ G.Adj a b ∧
    (∀ x ∈ V1, ∀ y ∈ V3, ¬ G.Adj x y) ∧
    (∀ x ∈ V1, ¬ G.Adj x b)
