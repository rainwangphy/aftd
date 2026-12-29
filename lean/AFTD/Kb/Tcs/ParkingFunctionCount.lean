import AFTD.Prelude
import AFTD.Kb.Tcs.ParkingFunctions

/-!
# parking_function_count

Topic: combinatorics   Node: ea539317b867

Provenance: formalization of a published result. Source: arXiv:2612.42426, Section 1

The number A(n, k) of parking functions of length n whose entries sum to k.
-/

/-- The number A(n, k) of parking functions of length n whose entries sum to k. -/
def parking_function_count (n : ℕ) (k : ℕ) : ℕ := ((parking_functions n).filter (fun a => ∑ i : Fin n, a i = k)).card
