import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.Op1056PenultimateFromFiniteCodeCertificates
import AFTD.Kb.Tcs.Op1056OneLiftCyclicBankValid
import AFTD.Kb.Tcs.Op1056OneLiftAllDimensions
import AFTD.Kb.Tcs.Op1056FiveFactorRecursiveBound
import AFTD.Kb.Tcs.Op1056TightPenultimateSquareCriterion
import AFTD.Kb.Tcs.Op1056LargestOnlyCarryOneLiftObstruction
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Op1056LargeAlphabetPenultimateObstruction

/-!
# op1056_penultimate_failure_one_lift_obstruction

Topic: combinatorics   Node: 4a006c3cba21

Provenance: original. Related work: OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Resolve the first lift in arbitrary information dimension. For a systematic packing test a mixed-alphabet second checksum with alphabet equal to the recursive budget. When the full systematic bound is unattainable, compare smaller packings and dominating codes at another power. The bounded-counterexample and finite-window reductions give finite searches at each fixed failure index.

Let n≥2 be natural and a a nondecreasing list of n+2 natural alphabet sizes all at least two, indexed from 0 through n+1. Write B=sum_{i<n}(a(i)−1). Assume a(n)≤B and a(n+1)≥1+B+(a(n)−1). Then there is a positive integer r for which the r-th power of the Cartesian product of the complete graphs of sizes a is not well-covered.
-/

open WCPSquare

theorem op1056_penultimate_failure_one_lift_obstruction (n : ℕ) (hn : 2 ≤ n)
    (a : Fin (n+2) → ℕ) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a (Fin.last n).castSucc ≤ ∑ i : Fin n,(a i.castSucc.castSucc-1))
    (last : 1+(∑ i : Fin n,(a i.castSucc.castSucc-1))+(a (Fin.last n).castSucc-1) ≤ a (Fin.last (n+1))) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) := by
  change check₁ a ≤ ∑ i,(info a i-1) at fail
  change 1+(∑ i,(info a i-1))+(check₁ a-1) ≤ check₂ a at last
  have pos : 2 ≤ check₁ a := lo _
  have room : (∑ i,(info a i-1))+check₁ a ≤ check₂ a := by omega
  by_cases small : n ≤ 3
  · interval_cases n
    · intro wc
      apply op1056_largest_only_carry_one_lift_obstruction 2 a (fun i => lo _) (fun _ _ le => mono le)
        (fun i => mono (show i.castSucc.castSucc ≤ (Fin.last 2).castSucc from i.isLt.le)) fail (by omega) room _ (wc 2 (by decide))
      intro i j ij jb; have h : i.val < j.val:=ij; omega
    · intro wc
      have res:=op1056_five_factor_recursive_bound a lo mono wc (Fin.last 3).castSucc (by decide)
      rw [WCPShortLift.prior_sum] at res
      change _ ≤ check₁ a at res; omega
  · exact op1056_penultimate_from_finite_code_certificates op1056_one_lift_cyclic_bank_valid op1056_one_lift_all_dimensions n (by omega) a lo mono fail room
