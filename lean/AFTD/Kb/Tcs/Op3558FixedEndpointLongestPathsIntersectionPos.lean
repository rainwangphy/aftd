import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440TwoFixedPathsSeventyFour

/-!
# op3558_fixed_endpoint_longest_paths_intersection_pos

Topic: graphs   Node: 96105d2516c1

Provenance: helper lemma. folklore

Let k ≥ 3 and let G be a finite simple k-connected graph. Let P and Q be simple paths, each of maximum length among all simple paths between its own prescribed pair of distinct endpoints. Then the number of common vertices of P and Q is at least 1.
-/

/-- Two fixed-endpoint longest paths in a k-connected graph (k ≥ 3) share at least 1 vertex. -/
theorem op3558_fixed_endpoint_longest_paths_intersection_pos
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 3 ≤ k) (hG : simple_graph_is_k_connected G k)
    {a b c d : V} (ha : a ≠ b) (hc : c ≠ d)
    (P : G.Walk a b) (hP : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (Q : G.Walk c d) (hQ : Q.IsPath) (hr : ∀ D : G.Walk c d, D.IsPath → D.length ≤ Q.length) :
    1 ≤ {v : V | v ∈ P.support ∧ v ∈ Q.support}.ncard := by
  have hk2 : 2 ≤ k := by omega
  have h74 := op3440_two_fixed_paths_seventy_four G k hk2 hG ha hc P hP hm Q hQ hr
  omega
