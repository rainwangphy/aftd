import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440TwoFixedPathsSeventyFour
import AFTD.Kb.Tcs.Op3440LongestCycleLengthLeLongestPathLengthAddOne
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.SimpleGraphIsKConnected

/-!
# op3440_detour_cummerbund_seventy_four

Topic: graphs   Node: 2136124ba375

Provenance: helper lemma. OP-3440, arXiv:2612.14683, Conjecture 1. Mixed corollary of op3440_two_fixed_paths_seventy_four by the cycle opening of op3440_detour_cummerbund_linear_intersection.

In a finite simple k-connected graph with k ≥ 2, if P is any longest simple path and C any longest simple cycle, both maximized over the entire graph, then k is at most 74 times the number of vertices common to P and C.
-/

theorem op3440_detour_cummerbund_seventy_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length) :
    k ≤ 74 * {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard := by
  classical
  have hl := op3440_k_connected_longest_cycle_length_gt G k hk hG C hC hCmax
  have hp := op3440_longest_cycle_length_le_longest_path_length_add_one G P hPmax C hC
  have hn : u ≠ v := by
    intro he
    have h1 := OP3440.Rect.pos_first P
    have h2 := OP3440.Rect.pos_last hP
    have h3 := congrArg (OP3440.Rect.pos P) he
    omega
  have ha := SimpleGraph.Walk.adj_penultimate hC.not_nil
  have hq := OP3440.edge_max ha (SimpleGraph.Walk.length_dropLast_add_one hC.not_nil)
    (by omega) hCmax
  have h := op3440_two_fixed_paths_seventy_four G k hk hG hn ha.ne.symm
    P hP (hPmax u v) C.dropLast hC.isPath_dropLast hq
  simpa only [OP3440.mem_dl hC] using h
