import AFTD.Prelude

/-!
# half_bundle_endpoint_rotation_gap

Topic: fair_division   Node: 1438295d5d3c

Provenance: helper lemma. OP-4146, IN-3199 campaign harvest. Multiple-price scheduling in deadlines.md. Experiments 85379 and 86161.

For the displayed reward tables, the first or last job induction and the rotations of the listed order or its reverse all earn strictly below the target. The target at rate c is c/n times the sum of each reward times its rank, with c equal to 6/7 for the five jobs of lengths 1,2,3,3,3 and 4/5 for the seven of lengths 1,3,4,8,9,10,10. Each triple gives the zero-based job index, deadline rank and reward. A job earns a reward if it starts strictly before its rank times its length. Each induction test puts one job first or last and credits the remaining jobs at c times the residual rank divided by n−1, rounding the rank down and clipping to [0,n−1], with full credit for automatically met deadlines. No original reward is automatic. Ties in length follow the listed order before rotation or reversal. A separate explicit permutation reaches the target in each example.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

namespace HalfEndGap

-- A triple records the zero-based job, its positive rank and the reward increment.
def pay (k : List ℕ) (L : List (ℕ × ℕ × ℕ)) (order : List ℕ) : ℕ :=
  (L.map fun e =>
    let prior := order.takeWhile fun j => j != e.1
    let start := (prior.map fun j => k.getD j 0).sum
    if start < e.2.1 * k.getD e.1 0 then e.2.2 else 0).sum

-- First or last placement of job r. Multiply each credit by q(n-1).
def child (k : List ℕ) (p q : ℕ) (L : List (ℕ × ℕ × ℕ)) (r : ℕ) (front : Bool) : ℕ :=
  let m := k.length - 1
  let a := k.getD r 0
  (L.map fun e =>
    let v := k.getD e.1 0
    let d := e.2.1 * v - (if front then a else 0)
    let credit := if e.1 = r then (if front then q*m else 0)
                  else if k.sum - a - v < d then q*m
                  else p * min m (d / v)
    credit * e.2.2).sum

-- The target is p/(qn) times the total rank-weighted price.
def fails (k : List ℕ) (p q : ℕ) (L : List (ℕ × ℕ × ℕ)) (success : List ℕ) : Bool :=
  let n := k.length
  let jobs := List.range n
  let target := p * (L.map fun e => e.2.1 * e.2.2).sum
  let rotated := fun (js : List ℕ) (r : ℕ) => js.drop r ++ js.take r
  L.all (fun e => decide (e.1 < n ∧ 1 ≤ e.2.1 ∧ e.2.1 ≤ n ∧
      (e.2.1+1) * k.getD e.1 0 ≤ k.sum)) &&
    decide (success.length = n) && jobs.all (fun r => success.contains r) &&
    decide (target ≤ q*n * pay k L success) &&
    jobs.all (fun r => decide (
      n * child k p q L r false < (n-1) * target ∧
      n * child k p q L r true < (n-1) * target ∧
      q*n * pay k L (rotated jobs r) < target ∧
      q*n * pay k L (rotated jobs.reverse r) < target))

end HalfEndGap

theorem half_bundle_endpoint_rotation_gap :
    HalfEndGap.fails [1,2,3,3,3] 6 7
      [(0,5,6488),(1,5,1422),(2,1,3265),(2,2,2090),(3,1,3791),(3,2,1422),
        (4,2,1170),(4,3,920)] [2,0,4,1,3] = true ∧
    HalfEndGap.fails [1,3,4,8,9,10,10] 4 5
      [(0,7,84),(1,7,12),(2,1,3),(2,7,68),(3,1,81),(4,1,81),(5,1,81),
        (6,1,66),(6,3,2)] [0,3,5,1,2,6,4] = true := by
  constructor <;> decide +kernel
