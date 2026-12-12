import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphInduce

/-!
# digraph_induce_decidable_adj

Topic: graphs   Node: e619dbe36ca6

Provenance: original. Related work: Mathlib.Combinatorics.Digraph.Basic

For any directed graph $F$ with decidable adjacency and any finite vertex subset $S$, the adjacency relation of the induced subdigraph `digraph_induce F S` is decidable.
-/

/-- Adjacency in an induced subdigraph is decidable when the ambient digraph has decidable adjacency. -/
instance digraph_induce_decidable_adj {V : Type*} (F : Digraph V) [DecidableRel F.Adj]
    (S : Finset V) : DecidableRel (digraph_induce F S).Adj := fun u v => inferInstanceAs (Decidable (F.Adj u.1 v.1))
