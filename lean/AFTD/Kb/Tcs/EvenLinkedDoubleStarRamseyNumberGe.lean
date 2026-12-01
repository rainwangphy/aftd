import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphRamseyNumber
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarVertexCount
import AFTD.Kb.Tcs.EvenLinkedDoubleStarConnected
import AFTD.Kb.Tcs.EvenLinkedDoubleStarIsBipartiteWith
import AFTD.Kb.Tcs.ConnectedBipartiteRamseyNumberGe

/-!
# even_linked_double_star_ramsey_number_ge

Topic: combinatorics   Node: 46383c0f2f23

Provenance: formalization of a published result. Source: arXiv:2611.19632 Lemma 2

For all natural numbers n, m, and p with m ≤ n and 1 ≤ p, the 2-color Ramsey number of the even-linked double star even_linked_double_star p n m satisfies simple_graph_ramsey_number (even_linked_double_star p n m) (even_linked_double_star p n m) ≥ max (2 * n + 2 * p - 1) (n + 2 * m + 3 * p - 1).
-/

open SimpleGraph Classical

/-- For all n ≥ m ≥ 0 and p ≥ 1, the 2-color Ramsey number of the even-linked double star S_{2p}(n, m) is at least max(2n + 2p - 1, n + 2m + 3p - 1). -/
theorem even_linked_double_star_ramsey_number_ge (p n m : ℕ)
    (hnm : m ≤ n) (hp : 1 ≤ p) :
    max (2 * n + 2 * p - 1) (n + 2 * m + 3 * p - 1) ≤
      simple_graph_ramsey_number (even_linked_double_star p n m) (even_linked_double_star p n m) := by
  obtain ⟨X,Y,bip,cov,xc,yc⟩ := even_linked_double_star_isBipartiteWith p n m hp
  have lb := connected_bipartite_ramsey_number_ge _ X Y (even_linked_double_star_connected p n m hp)
    (Finset.disjoint_coe.mp bip.disjoint) cov (fun {_ _} e => bip.mem_of_adj e) (by omega)
  rw [xc,yc,even_linked_double_star_vertex_count] at lb
  omega
