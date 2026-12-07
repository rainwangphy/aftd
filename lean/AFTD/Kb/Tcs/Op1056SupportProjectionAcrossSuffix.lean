import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056SupportBoundWellCoveredProjection
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower

/-!
# op1056_support_projection_across_suffix

Topic: combinatorics   Node: 29dab323c79e

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Conjecture 5.6 and Section 5.2. Iterate the one-coordinate support projection down the suffix.

Fix v at most n at most t. Assume that for each k from n to t-1 the alphabet at k exceeds the sum over i<k of binomial(k-1-i,k-v) times the i-th deficit. Well-coveredness at power t-v implies well-coveredness at power n-v on the first n factors.
-/

theorem op1056_support_projection_across_suffix (t n v : ℕ) (nv : v ≤ n) (nt : n ≤ t) (a : Fin t → ℕ)
    (fit : ∀ (k : Fin t),n ≤ k.val →
      (∑ i : Fin k.val,(k.val-1-i.val).choose (k.val-v)*(a (i.castLE k.isLt.le)-1)) < a k)
    (wc : simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-v))) :
    simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs
      (fun i : Fin n => a (i.castLE nt))) (n-v)) := by
  let good (k : ℕ) (h : k ≤ t) := simple_graph_is_well_covered (simple_graph_power
    (cartesian_product_complete_graphs (fun i : Fin k => a (i.castLE h))) (k-v))
  have down (k : ℕ) (h : n ≤ k) : ∀ kt : k ≤ t,good k kt → good n nt := by
    induction k,h using Nat.le_induction with
    | base => exact fun _ g => g
    | succ k nk ih =>
      intro kt g
      let p : Fin t := ⟨k,by omega⟩
      let A (i : Fin (k+1)) := a (i.castLE kt)
      have f : (∑ i : Fin k,(k-1-i.val).choose (k-v)*(A i.castSucc-1)) < A (Fin.last k) := fit p nk
      have eq : k-v+1=k+1-v := by omega
      apply ih (by omega)
      apply op1056_support_bound_well_covered_projection k (k-v) A f
      rw [eq]; exact g
  exact down t nt le_rfl wc
