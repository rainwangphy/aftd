import AFTD.Prelude

/-!
# moores_nim_moves

Topic: combinatorial_games   Node: d7f16b934a3e

Provenance: formalization of a published result. Source: arXiv:2612.25516 Section 4

In Moore's Nim on n piles with bound k, a legal move reduces the pile size in between 1 and k nonempty piles and leaves all other piles unchanged.
-/

/-- Move relation in Moore's Nim on n piles with move bound k. -/
def moores_nim_moves (n k : ℕ) (x y : Fin n → ℕ) : Prop := (∀ i, y i ≤ x i) ∧
   1 ≤ (Finset.univ.filter (fun i => y i < x i)).card ∧
   (Finset.univ.filter (fun i => y i < x i)).card ≤ k
