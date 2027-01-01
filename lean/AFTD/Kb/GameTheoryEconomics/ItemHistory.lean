import AFTD.Prelude

/-!
# item_history

Topic: fair_division   Node: b5cca9a4ed7d

Provenance: formalization of a published result. Source: arXiv:2612.48210 Section 2

Given n m : ℕ, valuation profile v : Fin n → Fin m → ℝ, and step t : Fin m, item_history v t is the list of length t.val + 1 of valuation vectors (fun i => v i s) for s from 0 to t.val.
-/

/-- The history of items arrived up to step t in an instance v. -/
def item_history {n m : ℕ} (v : Fin n → Fin m → ℝ) (t : Fin m) : List (Fin n → ℝ) := List.ofFn (fun (s : Fin (t.val + 1)) => fun i => v i ⟨s.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ s.is_lt) t.is_lt⟩)
