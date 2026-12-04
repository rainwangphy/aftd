import AFTD.Prelude
import AFTD.Kb.Tcs.CutPairConnectedCountFromNoncutDeletions
import AFTD.Kb.Tcs.FiniteNoncutDeletionCard
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo

/-!
# cut_two_root_connected_set_lower_bound

Topic: graphs   Node: 69308f4e1f49

Provenance: helper lemma. Rooted deletion counting toward OP-2743, arXiv:2612.00029.

Let G be a connected finite graph, and r and x two distinct vertices. Let a be the order of G minus the number of cut vertices other than r. At least a−1 connected vertex sets contain both vertices if x is not a cut, and at least a do if x is a cut.
-/

theorem cut_two_root_connected_set_lower_bound
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hg : G.Connected) (r x : V) (hne : r ≠ x) :
    Fintype.card V - ((CycleCut1491.cuts G).erase r).card -
        (if x ∈ CycleCut1491.cuts G then 0 else 1) ≤
      connected_vertex_subset_count_through_two G r x := by
  classical
  have hp := cut_pair_connected_count_from_noncut_deletions G hg r x
  have hc := finite_noncut_deletion_card (CycleCut1491.cuts G) r x hne
  have hs : ((Finset.univ : Finset V) \ (CycleCut1491.cuts G).erase r).card =
      Fintype.card V - ((CycleCut1491.cuts G).erase r).card := by
    rw [Finset.card_sdiff]
    simp
  rw [hs] at hc
  omega
