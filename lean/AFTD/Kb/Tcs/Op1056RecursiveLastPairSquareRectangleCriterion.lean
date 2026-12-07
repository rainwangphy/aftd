import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056BalancedPairRectangleSchedule
import AFTD.Kb.Tcs.Op1056LastPairSquareCriterionFromSchedule
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered

/-!
# op1056_recursive_last_pair_square_rectangle_criterion

Topic: combinatorics   Node: 27fca4091633

Provenance: original. Related work: OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Use the explicit pair schedule on the exact remaining rectangle when a missing information fibre is possible. The counting bound and the larger systematic packing give the opposite alternatives. Compared with the first-power Hamming-product characterization at https://doi.org/10.1080/00927872.2026.2616424 and the mixed-alphabet packing bounds at https://www.ce.cit.tum.de/fileadmin/w00cgn/lnt/staff/yehezkeally/YYconf10.pdf . The new criterion concerns maximal distance-three packings in the two-recursive-alphabet range.

Let n≥1 and s≥1 be natural, let u be natural, and let a be a list of n+2 natural alphabet sizes indexed from zero. Assume the first n sizes are nondecreasing and at least two. Let b(i)=a(i)−1 for 0≤i<n, and let B=sum_{i<n} b(i). Assume a(n)=B+s, a(n+1)=B+u and B+s≤u. The square of the Cartesian product of the n+2 complete graphs of sizes a(i) is well-covered if and only if the sum over all 0≤i<k<n of b(i)·min(s,b(k)) is strictly less than s·u.
-/

theorem op1056_recursive_last_pair_square_rectangle_criterion (n s u : ℕ) (a : Fin (n+2) → ℕ)
    (hn : 1 ≤ n) (pos : 1 ≤ s)
    (lo : ∀ i : Fin n,2 ≤ a i.castSucc.castSucc) (mono : Monotone (fun i : Fin n => a i.castSucc.castSucc))
    (first : a (Fin.last n).castSucc=(∑ i : Fin n,(a i.castSucc.castSucc-1))+s)
    (last : a (Fin.last (n+1))=(∑ i : Fin n,(a i.castSucc.castSucc-1))+u)
    (room : a (Fin.last n).castSucc ≤ u) :
    simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2) ↔
      (∑ k : Fin n,∑ i∈Finset.Iio k,(a i.castSucc.castSucc-1)*min s (a k.castSucc.castSucc-1)) < s*u := by
  apply op1056_last_pair_square_criterion_from_schedule n s u a hn pos lo mono first last room
  intro cap
  apply op1056_balanced_pair_rectangle_schedule n s u (fun i => a i.castSucc.castSucc-1) pos
  · intro i j h; exact Nat.sub_le_sub_right (mono h) _
  · rw [←first]; exact room
  · exact cap
