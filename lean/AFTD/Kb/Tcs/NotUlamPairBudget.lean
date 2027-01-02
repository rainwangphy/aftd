import AFTD.Prelude

/-!
# not_ulam_pair_budget

Topic: combinatorics   Node: 118dd28fbc71

Provenance: original. Related work: OP-4544, IN-4026. Auxiliary strengthening of the common-first-label case of the triple question in Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. This concerns partial words agreeing on a pair. See state/campaigns/ulam_three_anticode/pair-budget.md.

UPairBudget.claim is false. The claim quantifies over every natural number x, three lists S,T,U of natural numbers and Boolean rule H on such lists. Assume UPairBudget.priced x S T U, meaning each list has no repeats and their common intersection consists only of x. Keep the orders of each list accepted by H. Suppose UPairBudget.share x is true on the concatenation of the three lists of kept orders, so any two of those orders have a common label after x. The claimed UPairBudget.within S T U H says the three accepted fractions sum to at most one, with factorial denominators cleared.
-/

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

namespace UPairBudget

abbrev Row := List ℕ

def keep (S : Row) (H : Row → Bool) : List Row :=
  S.permutations'.filter H

def later (x : ℕ) (w : Row) := (w.dropWhile (· != x)).drop 1

def share (x : ℕ) (F : List Row) : Bool :=
  let tails := F.map (later x)
  tails.all fun u => tails.all fun v => u.any (fun j => v.contains j)

def priced (x : ℕ) (S T U : Row) : Prop :=
  S.Nodup ∧ T.Nodup ∧ U.Nodup ∧ x ∈ S ∧ x ∈ T ∧ x ∈ U ∧
    (S.filter fun j => T.contains j && U.contains j).length = 1

def within (S T U : Row) (H : Row → Bool) : Prop :=
  let m := S.length.factorial
  let n := T.length.factorial
  let p := U.length.factorial
  (keep S H).length * n * p + (keep T H).length * m * p +
    (keep U H).length * m * n ≤ m * n * p

def claim : Prop := ∀ (x : ℕ) (S T U : Row) (H : Row → Bool),
  priced x S T U →
  share x (keep S H ++ keep T H ++ keep U H) = true →
  within S T U H

private def exampleRule (w : Row) : Bool :=
  let t := later 5 w
  let a := t.contains 0
  let b := t.contains 1
  (a && b) || ((a || b) && decide (2 ≤ ([2,3,4].filter (fun j => t.contains j)).length))

end UPairBudget

open UPairBudget

theorem not_ulam_pair_budget : ¬ UPairBudget.claim := by
  intro h
  specialize h 5 [5,0,1] [5,0,2,3,4] [5,1,2,3,4] exampleRule
  have hp : priced 5 [5,0,1] [5,0,2,3,4] [5,1,2,3,4] := by
    unfold priced
    decide
  specialize h hp
  have hh : share 5 (keep [5,0,1] exampleRule ++ keep [5,0,2,3,4] exampleRule ++
      keep [5,1,2,3,4] exampleRule) = true := by decide +kernel
  apply (show ¬ within [5,0,1] [5,0,2,3,4] [5,1,2,3,4] exampleRule from by
    unfold within
    decide +kernel)
  exact h hh
