import AFTD.Prelude

/-!
# finite_bidding_bound

Topic: online_algorithms   Node: 0a7637e3f739

Provenance: formalization of a published result. Source: scout/2612-13287-multislope-ski-rental-the-deterministic-ratio-tends-to-4-an.md:533

For natural numbers n and k, B(n, k) is the real supremum of all values r such that there exists a finite set P of n positive real prices for which r equals the real infimum of all v such that there exists a family of k deterministic plans (each a subset of P containing sSup P) whose average payment against each target u in P is at most v * u, where each plan pays the sum of all its bids strictly less than u plus the infimum of its bids at least u.
-/

/-- The minimax competitive ratio B(n, k) of finite bidding with k equiprobable deterministic plans on n positive prices. -/
noncomputable def finite_bidding_bound (n k : ℕ) : ℝ := sSup {r : ℝ | ∃ (P : Finset ℝ), P.card = n ∧ (∀ p ∈ P, 0 < p) ∧
    r = sInf {v : ℝ | ∃ (plans : Fin k → Finset ℝ),
      (∀ j, plans j ⊆ P ∧ sSup (P : Set ℝ) ∈ plans j) ∧
      ∀ u ∈ P, (∑ j : Fin k, (((plans j).filter (· < u)).sum id + sInf {b : ℝ | b ∈ (plans j : Set ℝ) ∧ u ≤ b})) / (k : ℝ) ≤ v * u}}
