import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.SimpleGraphRamseyNumber
import AFTD.Kb.Tcs.EvenLinkedDoubleStarRamseyConjecture

/-!
# even_linked_double_star_short_link_ramsey_formula

Topic: combinatorics   Node: 341cfad65db6

Provenance: formalization of a published result. Source: https://arxiv.org/abs/2611.19632 Theorem 31, restricted to the nondegenerate range of OP-1853.

For p≥2 and n≥m≥2 with p−2≤m, the diagonal Ramsey number of the even-linked double star equals max(2n+2p−1,n+2m+3p−1).
-/

theorem even_linked_double_star_short_link_ramsey_formula (p n m : ℕ) (hp : 2 ≤ p) (hm : 2 ≤ m) (hnm : m ≤ n) (hshort : p-2 ≤ m) :
    simple_graph_ramsey_number (even_linked_double_star p n m) (even_linked_double_star p n m) = max (2*n+2*p-1) (n+2*m+3*p-1) := even_linked_double_star_ramsey_conjecture p n m hp hm hnm
