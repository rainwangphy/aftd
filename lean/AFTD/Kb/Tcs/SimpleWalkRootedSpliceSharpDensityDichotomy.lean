import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceGain
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceGainPosOfSparseArms
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceGainEventuallyNegOfDense
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndexDenseCorePendantSplice
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex

/-!
# simple_walk_rooted_splice_sharp_density_dichotomy

Topic: graphs   Node: 79423680c1df

Provenance: original. Related work: AFTD original follow-up to simple_walk_hitting_time_index_dense_core_pendant_splice, the K11 reversal, and the clique asymptotic question OP-2995. Related tree surgery by Palacios and Petojević, Mathematics 14 (2026), 2525, doi:10.3390/math14142525.

For every connected simple graph G with decidable adjacency on Fin p, p≥2, and every chosen root r, let m count the edges of the core. If m≤4(p−1), then for all natural arm lengths 1≤a≤b the signed change simple_walk_rooted_splice_gain G r a b is strictly positive. If 4(p−1)<m, there exists a natural N such that for every natural k≥N the signed change for two arms both of length k is strictly negative. The signed change is the hitting-time index of the single joined pendant path at r minus the index with the separate paths at that same root.
-/

theorem simple_walk_rooted_splice_sharp_density_dichotomy (p : ℕ) (hp : 2 ≤ p)
    (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (hc : G.Connected) (r : Fin p) :
    (G.edgeFinset.card ≤ 4*(p-1) → ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      0 < simple_walk_rooted_splice_gain G r a b) ∧
    (4*(p-1) < G.edgeFinset.card → ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      simple_walk_rooted_splice_gain G r k k < 0) := by
  refine ⟨?_,simple_walk_rooted_splice_gain_eventually_neg_of_dense p hp G hc r⟩
  intro hd a b ha hab
  by_cases h : G.edgeFinset.card ≤ a+b
  · exact simple_walk_rooted_splice_gain_pos_of_sparse_arms p hp G hc r hd a b ha hab h
  · exact sub_pos.mpr (simple_walk_hitting_time_index_dense_core_pendant_splice a b p G r ha hab hp hc (by omega))
