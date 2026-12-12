import AFTD.Prelude
import AFTD.Kb.Tcs.CutPotential

/-!
# cut_potential_comm

Topic: graphs   Node: 66ce4811393c

Provenance: helper lemma. scout/2612-15724-a-shortcut-to-the-hajnal-szemer-edi-theorem.md:99

The cut potential function is symmetric: for any finite simple graph G on a finite vertex type V with decidable equality and decidable adjacency, integer parameter m, and vertex subsets A, B : Finset V, cut_potential G m A B = cut_potential G m B A.
-/

/-- Symmetry of the cut potential function. -/
lemma cut_potential_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℤ) (A B : Finset V) :
    cut_potential G m A B = cut_potential G m B A := by
  have : Std.Symm G.Adj := G.symm
  dsimp [cut_potential, SimpleGraph.interedges]
  rw [Rel.card_interedges_comm A B]
  ring
