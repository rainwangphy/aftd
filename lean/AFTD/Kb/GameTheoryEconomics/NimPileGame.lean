import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ImpartialGame

/-!
# nim_pile_game

Topic: combinatorial_games   Node: 418bb535eb5c

Provenance: formalization of a published result. Source: arXiv:2612.25516 Section 1, Table 1, four rules with two Boolean switches

For natural numbers n and k and booleans exactCount and slow, define nim_pile_game n k exactCount slow as an ImpartialGame on positions Fin n → ℕ. Its moves x to y satisfy all the following. Each y i ≤ x i. The count of indices i with y i < x i is positive. This count equals k if exactCount is true and is at most k otherwise. If slow is true then x i ≤ y i + 1 for every i. Well-foundedness of reverse moves follows by strictly decreasing the sum of the coordinates.
-/

def nim_pile_game (n k : ℕ) (exactCount slow : Bool) : ImpartialGame (Fin n → ℕ) := {
  moves := fun x y =>
    (∀ i, y i ≤ x i) ∧
    (0 < (Finset.univ.filter (fun i => y i < x i)).card) ∧
    (if exactCount then (Finset.univ.filter (fun i => y i < x i)).card = k
     else (Finset.univ.filter (fun i => y i < x i)).card ≤ k) ∧
    (slow = true → ∀ i, x i ≤ y i + 1)
  wf := by
    refine (measure (fun x : Fin n → ℕ => ∑ i, x i)).wf.mono ?_
    intro y x h
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h.2.1
    exact Finset.sum_lt_sum (fun j _ => h.1 j)
      ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
}
