import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedSatClause

/-!
# max_sat_basic_sdp_solution

Topic: approximation   Node: 536cbc61fd42

Provenance: formalization of a published result. Source: arXiv:2611.38240, Section 2, Figure 1. Local assignments index the distinct variables by literal position. The n+1 vectors can be represented in dimension n+1.

For n : ℕ implicit and F : List (WeightedSatClause n), a feasible solution of the basic MAX SAT SDP is a structure max_sat_basic_sdp_solution F. Its fields are root : Fin (n+1) → ℝ, vec : Fin n → Fin (n+1) → ℝ, and μ : (j : Fin F.length) → (Fin (F.get j).lits.length → Bool) → ℝ, with the following constraints. root_unit and vec_unit require the dot product of root with itself and of each vec i with itself to be one. nonneg requires 0 ≤ μ j α for each j, α, and total requires ∑ α, μ j α = 1 for every j. For clause j write x_r = ((F.get j).lits.get r).1. Here α r is the truth value of variable x_r before applying the literal sign. first requires that for each j and position r, the sum of μ j α over α with α r true equals (1 - dotProduct root (vec x_r)) / 2. second requires that for every j and positions r,s the sum over α with α r ≠ α s equals (1 - dotProduct (vec x_r) (vec x_s)) / 2. Variables within a clause are distinct by WeightedSatClause.
-/

structure max_sat_basic_sdp_solution {n : ℕ} (F : List (WeightedSatClause n)) where
  root : Fin (n + 1) → ℝ
  vec : Fin n → Fin (n + 1) → ℝ
  μ : (j : Fin F.length) → (Fin (F.get j).lits.length → Bool) → ℝ
  root_unit : dotProduct root root = 1
  vec_unit : ∀ i, dotProduct (vec i) (vec i) = 1
  nonneg : ∀ j α, 0 ≤ μ j α
  total : ∀ j, ∑ α, μ j α = 1
  first : ∀ (j : Fin F.length) (r : Fin (F.get j).lits.length), (∑ α : Fin (F.get j).lits.length → Bool, if α r then μ j α else 0) =
    (1 - dotProduct root (vec ((F.get j).lits.get r).1)) / 2
  second : ∀ (j : Fin F.length) (r s : Fin (F.get j).lits.length), (∑ α : Fin (F.get j).lits.length → Bool, if α r ≠ α s then μ j α else 0) =
    (1 - dotProduct (vec ((F.get j).lits.get r).1) (vec ((F.get j).lits.get s).1)) / 2
