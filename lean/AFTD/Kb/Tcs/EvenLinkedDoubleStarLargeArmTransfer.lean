import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.SimpleGraphRamseyNumber
import AFTD.Kb.Tcs.EvenLinkedDoubleStarSmallerArmSubgraph
import AFTD.Kb.Tcs.SimpleGraphRamseyProperty

/-!
# even_linked_double_star_large_arm_transfer

Topic: combinatorics   Node: bd8d9fc33c3a

Provenance: helper lemma. https://arxiv.org/abs/2611.19632 Theorem 31 and Lemma 2; conditional monotonicity corollary for the long-link regime.

If p≥2, m≤p−2 and n+4≥3p, the short-link Ramsey formula at smaller arm p−2 and the conjectured lower bound at smaller arm m imply the exact conjectured Ramsey number at m.
-/

open SimpleGraph Classical
open scoped BigOperators

theorem even_linked_double_star_large_arm_transfer (p n m : ℕ) (hp : 2 ≤ p)
    (hn : 3*p ≤ n+4) (hm : m ≤ p-2)
    (hshort : simple_graph_ramsey_number (even_linked_double_star p n (p-2))
      (even_linked_double_star p n (p-2)) =
      max (2*n+2*p-1) (n+2*(p-2)+3*p-1))
    (hlower : max (2*n+2*p-1) (n+2*m+3*p-1) ≤
      simple_graph_ramsey_number (even_linked_double_star p n m) (even_linked_double_star p n m)) :
    simple_graph_ramsey_number (even_linked_double_star p n m) (even_linked_double_star p n m)
      = max (2*n+2*p-1) (n+2*m+3*p-1) := by
  apply le_antisymm _ hlower
  let U := even_linked_double_star p n (p-2)
  let T := even_linked_double_star p n m
  let S := {r : ℕ | 0 < r ∧ simple_graph_ramsey_property U U r}
  have hmin : sInf S = 2*n+2*p-1 := by
    change simple_graph_ramsey_number U U = _
    rw [hshort]; omega
  have hs : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hmin
    omega
  have hmem := Nat.sInf_mem hs
  rw [hmin] at hmem
  have hcopy := even_linked_double_star_smaller_arm_subgraph p n m (p-2) hm
  have ht : 0 < 2*n+2*p-1 ∧ simple_graph_ramsey_property T T (2*n+2*p-1) := by
    refine ⟨hmem.1, fun G => ?_⟩
    exact (hmem.2 G).imp (fun h => hcopy.trans h) (fun h => hcopy.trans h)
  exact le_trans (Nat.sInf_le (s := {r : ℕ | 0 < r ∧ simple_graph_ramsey_property T T r}) ht) (le_max_left _ _)
