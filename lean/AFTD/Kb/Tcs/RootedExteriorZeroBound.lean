import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalBlockPath

/-!
# rooted_exterior_zero_bound

Topic: graphs   Node: a3a4b3fa3346

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

The bound for zero cuts away from the root at order n requires H at least 1 plus n choose 2, and N at least n(n−1)+1 minus the indicator of n=3. The latter inequality may instead be replaced at n=4 by N≥11 and H≥8, or at n=5 by N≥20 and H≥16.
-/

open CycleCut1491.Word in
def rooted_exterior_zero_bound (n : ℕ) (N H : ℤ) : Prop :=
  x n + 1 ≤ H ∧ (2*x n + 1 - delta n ≤ N ∨
    (n=4 ∧ 11 ≤ N ∧ 8 ≤ H) ∨ (n=5 ∧ 20 ≤ N ∧ 16 ≤ H))
