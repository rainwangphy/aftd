import AFTD.Prelude

/-!
# cycle_offline_opt

Topic: online_algorithms   Node: b84b828449a9

Provenance: formalization of a published result. Source: arXiv:2612.41539, A tighter analysis of randomized cycle exploration, Section 1

Given a list `edges : List ℝ` of edge weights, the optimal offline tour cost `cycle_offline_opt edges` is the minimum of `edges.sum` and `2 * (edges.sum - edges.foldl max 0)`.
-/

/-- Optimal offline tour cost on a weighted cycle. -/
def cycle_offline_opt (edges : List ℝ) : ℝ :=
  let total := edges.sum
  let max_e := edges.foldl max 0
  min total (2 * (total - max_e))
