import AFTD.Prelude
import AFTD.Kb.Tcs.HittingSplicePathPairGain

/-!
# hitting_splice_path_pair_gain_zero_attachment

Topic: graphs   Node: 62e10ce177f6

Provenance: helper lemma. Finite line-coordinate reduction for the rooted pendant-path splice question OP-2995. The graph index is motivated by arXiv:2611.34295, Section 3. Experiment 51874.

Keeping the core at position zero leaves the path-pair gain zero.
-/

theorem hitting_splice_path_pair_gain_zero_attachment (m t : ℕ) : hitting_splice_path_pair_gain m t 0 = 0 := by simp [hitting_splice_path_pair_gain,SpliceLine.pairs]
