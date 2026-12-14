import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedMarkedTailCount

/-!
# connected_marked_tail_count_gt_card

Topic: graphs   Node: 57c3d4a60ac6

Provenance: helper lemma. arXiv:2612.00029

For an arbitrary finite type V, a simple graph H on V, a finset S of vertices, and a natural number k strictly greater than the cardinality of V, the connected marked tail count connected_marked_tail_count H S k equals 0.
-/

/-- When k strictly exceeds the number of vertices, the connected marked tail count is zero. -/
theorem connected_marked_tail_count_gt_card {V : Type*} [Fintype V]
    (H : SimpleGraph V) (S : Finset V) (k : ℕ) (hk : Fintype.card V < k) :
    connected_marked_tail_count H S k = 0 := by
  classical
  unfold connected_marked_tail_count
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro X _ ⟨_, hcard, _⟩
  have := Finset.card_le_univ X
  omega
