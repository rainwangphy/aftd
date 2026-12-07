import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056RecursiveTailGrowth
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op1056_recursive_tail_affine_capacity

Topic: combinatorics   Node: 1b7ac5833257

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2; tail-growth bound for compressed information checks.

If every alphabet after index j satisfies the recursive bound, the number c is positive and c+2q is at most one plus the sum of deficits through j, then every later alphabet at index k is at least c+(k-j+1)q.
-/

theorem op1056_recursive_tail_affine_capacity (t : ℕ) (a : Fin t → ℕ) (j : Fin t)
    (tail : ∀ k, j < k → 1+∑ i∈Finset.Iio k, (a i-1) ≤ a k) (c q : ℕ) (hc : 0 < c)
    (fit : c+2*q ≤ (∑ i∈Finset.Iio j, (a i-1))+(a j-1)+1) :
    ∀ k, j < k → c+(k.val-j.val+1)*q ≤ a k := by
  intro k hk
  let D := (∑ i∈Finset.Iio j, (a i-1))+(a j-1)
  let n := k.val-j.val-1
  have grow : 2^n*D+1 ≤ a k := op1056_recursive_tail_growth t a j tail k hk
  have hi : j.val < k.val := hk
  have E : k.val-j.val+1=n+2 := by dsimp [n]; omega
  change c+2*q ≤ D+1 at fit
  have p : n+1 ≤ 2^n := n.lt_two_pow_self
  have H := Nat.mul_le_mul_right D p
  rw [Nat.add_mul,one_mul] at H
  have M := Nat.mul_le_mul_left n (show q ≤ D by omega)
  rw [E,Nat.add_mul]
  omega
