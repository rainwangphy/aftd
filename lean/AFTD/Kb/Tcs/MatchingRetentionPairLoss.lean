import AFTD.Prelude

/-!
# matching_retention_pair_loss

Topic: combinatorics   Node: 7b81b33deda5

Provenance: helper lemma. IN-3305, OP-4566. Counterexample to the proposed intermediate inequality for the block budget on specified pairs. See experiments 90983 and 90989.

For the explicit nine edge profiles on groups of sizes 2,2,7,5 in Retain.PairLoss.step, three disjoint edges fit exactly when the complementary profile loses, and three but not four fit on the full ground. Both two-site groups are minimal winners. With zero sites of the first pair there are 2581 ways to pack at least two, counting subsets admitting a packing once each. With one prescribed site or with both sites of that pair the counts admitting three are respectively 1140 and 2581. On the residual ground the reflected count against the first singleton section is 989 and its disjoint occurrence count is 674. Thus the one-pair contraction gain 2581−2·1140 is strictly less than half the intrinsic pair cost 989−674.
-/

namespace Retain.PairLoss

abbrev Profile := ℕ → ℕ → ℕ → ℕ → Bool

def step (P : Profile) (i j d z : ℕ) : Bool :=
  (decide (4 ≤ d ∧ 1 ≤ z) && P i j (d-4) (z-1)) ||
  (decide (5 ≤ d) && P i j (d-5) z) ||
  (decide (2 ≤ i) && P (i-2) j d z) ||
  (decide (2 ≤ j) && P i (j-2) d z) ||
  (decide (1 ≤ i ∧ 4 ≤ d) && P (i-1) j (d-4) z) ||
  (decide (1 ≤ i ∧ 3 ≤ z) && P (i-1) j d (z-3)) ||
  (decide (1 ≤ j ∧ 2 ≤ d) && P i (j-1) (d-2) z) ||
  (decide (1 ≤ j ∧ 1 ≤ d ∧ 5 ≤ z) && P i (j-1) (d-1) (z-5)) ||
  (decide (1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ d ∧ 2 ≤ z) && P (i-1) (j-1) (d-1) (z-2))

def one := step (fun _ _ _ _ => true)
def two := step one
def three := step two

def saturated : Bool :=
  (List.range 3).all fun i => (List.range 3).all fun j =>
    (List.range 8).all fun d => (List.range 6).all fun z =>
      three i j d z != one (2-i) (2-j) (7-d) (5-z)

def weight (P : ℕ → ℕ → Bool) : ℕ :=
  ((List.range 8).map fun d => Nat.choose 7 d *
    ((List.range 6).map fun z => if P d z then Nat.choose 5 z else 0).sum).sum

def mass (P : Profile) (i : ℕ) : ℕ :=
  ((List.range 3).map fun j => Nat.choose 2 j * weight (P i j)).sum

def reflected (d z : ℕ) : Bool :=
  one 0 0 d z && one 1 0 (7-d) (5-z)

def apart (d z : ℕ) : Bool :=
  (List.range (d+1)).any fun x => (List.range (z+1)).any fun y =>
    one 0 0 x y && one 1 0 (d-x) (z-y)

end Retain.PairLoss

open Retain.PairLoss in
theorem matching_retention_pair_loss :
    saturated = true ∧ three 2 2 7 5 = true ∧ step three 2 2 7 5 = false ∧
    one 2 0 0 0 = true ∧ one 0 2 0 0 = true ∧
    one 1 0 0 0 = false ∧ one 0 1 0 0 = false ∧
    mass two 0 = 2581 ∧ mass three 1 = 1140 ∧ mass three 2 = 2581 ∧
    weight reflected = 989 ∧ weight apart = 674 ∧
    mass two 0 + weight apart < weight reflected + 2 * mass three 1 := by
  have ht : mass two 0 = 2581 := by decide +kernel
  have hu : mass three 1 = 1140 := by decide +kernel
  have hr : weight reflected = 989 := by decide +kernel
  have ha : weight apart = 674 := by decide +kernel
  refine ⟨?_,?_,?_,?_,?_,?_,?_,ht,hu,?_,hr,ha,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [ht,hu,hr,ha]
    decide
