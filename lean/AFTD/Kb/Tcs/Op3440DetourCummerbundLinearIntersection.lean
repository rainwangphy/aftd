import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440TwoFixedPathsLinearIntersection
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.Op3440LongestCycleLengthLeLongestPathLengthAddOne

/-!
# op3440_detour_cummerbund_linear_intersection

Topic: graphs   Node: 11ccd0d0d5dc

Provenance: original. Related work: Mixed specialization of op3440_two_fixed_paths_linear_intersection for arXiv:2612.14683, Conjecture 1.

For every integer k at least 2, in any finite simple k-connected graph, any longest simple path P and any longest simple cycle C satisfy k ≤ 400 times the number of common vertices of P and C. Both lengths are maximized over all choices of endpoints or basepoint, respectively.
-/

theorem op3440_detour_cummerbund_linear_intersection {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length) :
    k ≤ 400 * {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard := by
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
  have h := op3440_two_fixed_paths_linear_intersection G k hk hG hn ha.ne.symm
    P hP (hPmax u v) C.dropLast hC.isPath_dropLast hq
  simpa only [OP3440.mem_dl hC] using h
