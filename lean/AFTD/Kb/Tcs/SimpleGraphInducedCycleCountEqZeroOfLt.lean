import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphInducedCycleCount

/-!
# simple_graph_induced_cycle_count_eq_zero_of_lt

Topic: graphs   Node: 9edb77c34558

Provenance: helper lemma. folklore

If a finite simple graph G has strictly fewer than k vertices, then the number of k-vertex subsets inducing a cycle of length k is zero.
-/

/-- If a graph has strictly fewer than k vertices, it contains no induced k-cycles. -/
theorem simple_graph_induced_cycle_count_eq_zero_of_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (h : Fintype.card V < k) :
    simple_graph_induced_cycle_count G k = 0 := by
  classical
  unfold simple_graph_induced_cycle_count
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ hs
  rcases hs with ⟨e⟩
  have hcard : s.card = k := by
    have h1 : Fintype.card (s : Set V) = Fintype.card (Fin k) :=
      Fintype.card_congr e.toEquiv
    simpa [Fintype.card_coe] using h1
  have hle : s.card ≤ Fintype.card V := Finset.card_le_univ s
  omega
