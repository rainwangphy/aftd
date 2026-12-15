import AFTD.Prelude

/-!
# interval_greedy_value

Topic: learning   Node: 56d57dc1b8e3

Provenance: formalization of a published result. Source: Miit Daga and Swarna Priya Ramu, How many mistakes does it take to learn an interval? Exact Littlestone dimensions of intervals and their unions, arXiv:2611.28727, Conjecture 31 (all positions), Sections 5 and 9, equation (2) and Theorem 30 step 1. https://arxiv.org/pdf/2611.28727

A rational function of a natural step budget k and a list P of natural piece measures. With no budget return zero. Otherwise take p to be the maximum of 1 and all entries. Return zero if p ≤ 1. For p > 1 let t be the integer base-two logarithm of p and a = max(2^(t−1), p−2^t). Remove the first occurrence of p, prepend a and then p−a in that order as the first two entries, and decrease the budget by one. Return half the sum of the immediate reward t+(p−2^t)/2^t in rational arithmetic and the recursively computed value on this new list.
-/

def interval_greedy_value : ℕ → List ℕ → ℚ
  | 0, _ => 0
  | k + 1, P =>
    let p := P.foldr max 1
    if p ≤ 1 then 0 else
      let t := Nat.log 2 p
      let a := max (2 ^ (t - 1)) (p - 2 ^ t)
      let reward : ℚ := (t : ℚ) + ((p : ℚ) - 2 ^ t) / 2 ^ t
      (reward + interval_greedy_value k (a :: (p - a) :: P.erase p)) / 2
