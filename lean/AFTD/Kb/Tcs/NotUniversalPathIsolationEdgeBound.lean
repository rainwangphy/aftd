import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsPathOfOrder
import AFTD.Kb.Tcs.BinaryShiftGraphBounds
import AFTD.Kb.Tcs.BinaryShiftPathIsolationCounterexamples

/-!
# not_universal_path_isolation_edge_bound

Topic: graphs   Node: ece682552add

Provenance: original. Related work: OP-4818, Conjecture 1.2 and Problem 3.1 of arXiv:2612.48394, https://arxiv.org/pdf/2612.48394#page=4. Theorem 2.1 establishes the bound for paths on eight vertices. The proposed bound for all larger orders is a conjecture. Negation of the universal path-isolation conjecture. The counterexamples also apply to the range k at least nine asked about in OP-4818.

It is false that for every natural number k at least eight and every finite connected simple graph G with decidable adjacency other than the cycle of order k+3, there exists a vertex set S with (k+4) times its size at most twice the number of edges of G such that every injective sequence of k vertices with consecutive vertices adjacent has at least one vertex in S or adjacent to a vertex of S. Extra edges between vertices in the sequence are permitted.
-/

theorem not_universal_path_isolation_edge_bound :
    ¬ (∀ (k : ℕ), 8 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.Connected →
      ¬ Nonempty (G ≃g SimpleGraph.cycleGraph (k + 3)) →
      ∃ S : Finset V, (k + 4) * S.card ≤ 2 * G.edgeFinset.card ∧
        ∀ p : Fin k → V, simple_graph_is_path_of_order G k p →
          ∃ i : Fin k, ∃ v ∈ S, v = p i ∨ G.Adj v (p i)) := by
  intro h
  obtain ⟨i,_,_,hc,_,ne,no⟩ := binary_shift_path_isolation_counterexamples 475 le_rfl
  exact no (h 475 (by omega) _ (BinaryShift.graph (18+2*i)) hc ne)
