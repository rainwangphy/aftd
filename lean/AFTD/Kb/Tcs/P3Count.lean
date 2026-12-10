import AFTD.Prelude

/-!
# p3_count

Topic: graphs   Node: 25519f3c0b2d

Provenance: formalization of a published result. Source: arXiv:2612.12043 Section 1

The number P(G) of 3-element vertex subsets of G that induce a path P3, i.e., whose induced subgraph has exactly two edges.
-/

/-- The number P(G) of 3-element vertex subsets of G that induce a path P3. -/
noncomputable def p3_count {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := open scoped Classical in ((Finset.univ.powersetCard 3).filter fun (T : Finset V) => (G.induce (T : Set V)).edgeFinset.card = 2).card
