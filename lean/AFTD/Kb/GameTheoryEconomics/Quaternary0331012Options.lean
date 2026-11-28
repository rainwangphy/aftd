import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Quaternary0331012HeapOptions

/-!
# quaternary_0331012_options

Topic: combinatorial_games   Node: e3ae099a7fa9

Provenance: formalization of a published result. Source: arXiv:2611.29198, Section 2.1 & Theorem 5.4

In the quaternary game 0.331012, the set of follower positions reachable by a legal move on either heap from a two-heap position (x, y).
-/

/-- Follower positions for a two-heap position in 0.331012. -/
def quaternary_0331012_options (x y : ℕ) : Finset (ℕ × ℕ) :=
  ((quaternary_0331012_heap_options x).image (fun x' => (x', y))) ∪
  ((quaternary_0331012_heap_options y).image (fun y' => (x, y')))
