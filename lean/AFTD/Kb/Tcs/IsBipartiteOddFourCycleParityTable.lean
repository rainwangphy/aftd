import AFTD.Prelude

/-!
# IsBipartiteOddFourCycleParityTable

Topic: graphs   Node: 00359fd98837

Provenance: original. Related work: arXiv:2611.21516

A subset F of pairs of 2-subsets of [m] and [n] is a bipartite odd four-cycle parity table if for every 3-element subset S of [m] and 3-element subset T of [n], the intersection of F with the Cartesian product of the 2-subsets of S and the 2-subsets of T has odd cardinality.
-/

/-- Predicate for a binary table of 4-cycles in K_{m,n} whose 3-by-3 block intersections are all odd. -/
def IsBipartiteOddFourCycleParityTable (m n : ℕ) (F : Finset (Finset (Fin m) × Finset (Fin n))) : Prop := F ⊆ (Finset.univ : Finset (Fin m)).powersetCard 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2 ∧
  ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
  ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
    Odd (F ∩ (S.powersetCard 2 ×ˢ T.powersetCard 2)).card
