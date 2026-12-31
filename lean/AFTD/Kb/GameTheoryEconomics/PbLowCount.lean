import AFTD.Prelude

/-!
# pb_low_count

Topic: fair_division   Node: c0c6ce9889c1

Provenance: formalization of a published result. Source: arXiv:2612.48002 Section 2.1

Given a valuation profile v : Fin n → G → ℝ, ratios r : Fin n → ℝ, an allocation X : Fin n → Finset G where G has decidable equality, and an agent index i : Fin n, pb_low_count v r X i is the cardinality of the finset of goods g ∈ X i where v i g ≠ r i.
-/

open Classical in
/-- Count of low goods for agent i in bundle X i. -/
noncomputable def pb_low_count {n : ℕ} {G : Type*} [DecidableEq G]
    (v : Fin n → G → ℝ) (r : Fin n → ℝ) (X : Fin n → Finset G) (i : Fin n) : ℕ := ((X i).filter (fun g => v i g ≠ r i)).card
