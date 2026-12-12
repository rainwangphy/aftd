import AFTD.Prelude

/-!
# cut_potential

Topic: graphs   Node: 9d10b15c75f8

Provenance: formalization of a published result. Source: scout/2612-15724-a-shortcut-to-the-hajnal-szemer-edi-theorem.md:99

For a finite simple graph G on a finite vertex type V with decidable equality and decidable adjacency, an integer parameter m, and vertex subsets A, B : Finset V, the cut potential function cut_potential G m A B is defined as m * (G.interedges A B).card - (A.card : ℤ) * B.card.
-/

/-- The cut potential function m * e(A, B) - |A| * |B| across subsets A and B. -/
def cut_potential {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℤ) (A B : Finset V) : ℤ :=
  m * (G.interedges A B).card - (A.card : ℤ) * B.card
