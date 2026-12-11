import AFTD.Prelude

/-!
# one_bit_cow_expected_cost

Topic: online_algorithms   Node: 07c2280f63fd

Provenance: formalization of a published result. Source: arXiv:2612.17040 Section 3.1

The expected search cost of the 1BitCow algorithm on target t : ℝ, which returns 0 if t = 0, and for t ≠ 0 is the average (with probability 1/2 each) of the search costs of the two geometric strategies with ratio r = 1 + √2 and offset 0 starting right and left, where round i moves distance r^i in the initial direction if i is even and in the opposite direction if i is odd, finding t in the first round in the direction of t with turn point at least |t|, with cost 2 * (∑ j < i, r^j) + |t|.
-/

/-- Expected search cost of the 1BitCow algorithm on target t with ratio 1 + √2, returning 0 if t = 0. -/
noncomputable def one_bit_cow_expected_cost (t : ℝ) : ℝ :=
  if t = 0 then 0 else
    open Classical in
    let r : ℝ := 1 + Real.sqrt 2
    let cost (initial_right : Bool) : ℝ :=
      let target_right : Bool := 0 < t
      let is_finding (i : ℕ) : Prop :=
        (if i % 2 = 0 then initial_right else !initial_right) = target_right ∧
        |t| ≤ r ^ i ∧
        ∀ j < i, (if j % 2 = 0 then initial_right else !initial_right) = target_right → r ^ j < |t|
      if h : ∃ i, is_finding i then
        2 * (∑ j ∈ Finset.range (Classical.choose h), r ^ j) + |t|
      else 0
    (1 / 2 : ℝ) * (cost true + cost false)
