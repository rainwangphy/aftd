import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056TightPenultimateSquareCriterion
import AFTD.Kb.Tcs.Op1056RecursiveSuffixGeometricWcpPrefix
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs

/-!
# op1056_tight_suffix_square_criterion

Topic: combinatorics   Node: 09941dd81091

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Pascal recurrence makes the excess of the first support sum over the total deficit invariant across every tight extension. Apply the sharp tight-penultimate criterion to the final pair.

Let n≥1 and L≥0 be natural numbers, and b a nondecreasing sequence of natural deficits, positive through the first n+L+2 indices. Assume b(k)=sum_{i<k} b(i) at each index n≤k<n+L+2. The square of the Cartesian product of the first n+L+2 complete graphs of sizes b(i)+1 is well-covered if and only if sum_{i<n}(n−1−i)·b(i)≤sum_{i<n} b(i).
-/

open WCPEnvelope WCPSquare

theorem op1056_tight_suffix_square_criterion (n L : ℕ) (hn : 1 ≤ n) (b : ℕ → ℕ)
    (lo : ∀ i,n+L+2 > i → 1 ≤ b i) (mono : Monotone b)
    (tight : ∀ k,n ≤ k → k < n+L+2 → b k=total b k) :
    simple_graph_is_well_covered
        (simple_graph_power (cartesian_product_complete_graphs
          (fun i : Fin (n+L+2) => b i.val+1)) 2) ↔
      support b n 1 ≤ total b n := by
  classical
  let k := n+L
  let a (i : Fin (k+2)) := b i.val+1
  have drift (v : ℕ) (nv : n ≤ v) : v ≤ k →
      WCPEnvelope.support b v 1+total b n = total b v+WCPEnvelope.support b n 1 := by
    induction v,nv using Nat.le_induction with
    | base => intro _; omega
    | succ v nv ih =>
      intro vk
      have prev := ih (by omega)
      have next := tight v nv (by dsimp [k] at vk; omega)
      rw [support_succ b v 0,support_zero,total_succ]
      change WCPEnvelope.support b v 1+total b v+total b n=total b v+b v+WCPEnvelope.support b n 1
      omega
  have dk := drift k (by dsimp [k]; omega) le_rfl
  have infoeq (i : Fin k) : info a i-1=b i.val := by simp [a,info]
  have sum : (∑ i : Fin k,(info a i-1))=total b k := Finset.sum_congr rfl (fun i _ => infoeq i)
  have wt : (∑ i : Fin k,(k-1-i.val)*(info a i-1))=WCPEnvelope.support b k 1 := by
    unfold WCPEnvelope.support
    simp [infoeq]
  have e₁ : check₁ a=total b k+1 := by
    change b k+1=total b k+1
    rw [tight k (by dsimp [k]; omega) (by dsimp [k]; omega)]
  have e₂ : check₂ a=2*total b k+1 := by
    change b (k+1)+1=2*total b k+1
    rw [tight (k+1) (by dsimp [k]; omega) (by dsimp [k]; omega),total_succ,
      tight k (by dsimp [k]; omega) (by dsimp [k]; omega)]; omega
  have lower (i : Fin k) : 2 ≤ info a i := by
    change 2 ≤ b i.val+1
    have := lo i.val (by have := i.isLt; dsimp [k] at *; omega); omega
  have order : Monotone (info a) := by
    intro i j ij; exact Nat.add_le_add_right (mono (show i.val ≤ j.val from ij)) _
  rw [op1056_tight_penultimate_square_criterion k a (by dsimp [k]; omega) lower order
      (by rw [sum,e₁]) (by rw [sum,e₂]),sum,wt,e₂]
  omega
