import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionOmissionObstruction

/-!
# matching_retention_normalized_log_concavity_obstruction

Topic: combinatorics   Node: 8d47ad5b6396

Provenance: original. Related work: IN-3515, OP-4566, arXiv:1801.05471 Conjecture 3. Normalized rank counts in interpolation.md. A strengthening suggested within this campaign, not a conjecture of the source paper. Experiments 89787.

All six assertions below hold jointly for the explicit sixteen-site truth tables in Retain.RankProfile. Write atLeast k for the result of k disjoint extensions, count k for the successive population difference, and full and rev for the full table and bit reversal from Retain.Omissions. First, atLeast 4 is nonzero. Second, atLeast 5 is zero. Third, atLeast 1 equals full 16 minus rev 16 applied to atLeast 4. Fourth, atLeast 2 equals full 16 minus rev 16 applied to atLeast 3. Fifth, the list of count 0, count 1, count 2, count 3, count 4 equals the list 3697, 16627, 24888, 16627, 3697 in that order. Sixth, in natural numbers, (count 2) squared times binomial(4,1) times binomial(4,3) is strictly less than count 1 times count 3 times the square of binomial(4,2). This last comparison is the cross-multiplied failure of normalized log-concavity.
-/

set_option maxRecDepth 6500
set_option maxHeartbeats 3500000

namespace Retain.RankProfile
open Retain.Omissions

/-- Bit S of the result asks for a listed mask e contained in S with
bit S minus e set in t. Thus the added mask is disjoint from the old packing. -/
def adjoin (t : ℕ) (masks : List ℕ) : ℕ :=
  masks.foldl (fun u e => u ||| ((t <<< e) &&& cone 16 e)) 0

def four : List ℕ := [3,5,9,14]
def five : List ℕ := [7,11,13,14,19,21,22,25,26,28]

/-- Sites 0 and 1 are special. The other blocks start at 2, 6 and 11.
An edge is a pair through 0, a winning mask of one block, or 1 together
with the complement of a winning generator in each of the three blocks.
The nested calls for the last case choose the three pieces independently. -/
def extend (t : ℕ) : ℕ :=
  let star := adjoin t ((List.range 15).map (fun i => 1 + (1 <<< (i+1))))
  let x := adjoin t (four.map (fun e => e <<< 2))
  let y := adjoin t (five.map (fun e => e <<< 6))
  let z := adjoin t (five.map (fun e => e <<< 11))
  let b := adjoin t [2]
  let bx := adjoin b (four.map (fun e => (15-e) <<< 2))
  let bxy := adjoin bx (five.map (fun e => (31-e) <<< 6))
  let bxyz := adjoin bxy (five.map (fun e => (31-e) <<< 11))
  star ||| x ||| y ||| z ||| bxyz

/-- The subsets supporting at least k disjoint edges, as a truth table. -/
def atLeast : ℕ → ℕ
  | 0 => full 16
  | k+1 => extend (atLeast k)

def count (k : ℕ) := pop 16 (atLeast k) - pop 16 (atLeast (k+1))

end Retain.RankProfile

open Retain.Omissions Retain.RankProfile in
/-- All six assertions below hold jointly for the explicit sixteen-site truth tables in Retain.RankProfile. Write atLeast k for the result of k disjoint extensions, count k for the successive population difference, and full and rev for the full table and bit reversal from Retain.Omissions. First, atLeast 4 is nonzero. Second, atLeast 5 is zero. Third, atLeast 1 equals full 16 minus rev 16 applied to atLeast 4. Fourth, atLeast 2 equals full 16 minus rev 16 applied to atLeast 3. Fifth, the list of count 0, count 1, count 2, count 3, count 4 equals the list 3697, 16627, 24888, 16627, 3697 in that order. Sixth, in natural numbers, (count 2) squared times binomial(4,1) times binomial(4,3) is strictly less than count 1 times count 3 times the square of binomial(4,2). This last comparison is the cross-multiplied failure of normalized log-concavity. -/
theorem matching_retention_normalized_log_concavity_obstruction :
    atLeast 4 ≠ 0 ∧ atLeast 5 = 0 ∧
    atLeast 1 = full 16 - rev 16 (atLeast 4) ∧
    atLeast 2 = full 16 - rev 16 (atLeast 3) ∧
    [count 0, count 1, count 2, count 3, count 4] = [3697,16627,24888,16627,3697] ∧
    count 2 ^ 2 * Nat.choose 4 1 * Nat.choose 4 3 <
      count 1 * count 3 * Nat.choose 4 2 ^ 2 := by
  decide +kernel
