import AFTD.Prelude

/-!
# pb_aux_val

Topic: fair_division   Node: 136b87a4a5f9

Provenance: formalization of a published result. Source: arXiv:2612.48002 Section 2.1

For n agents indexed by Fin n and a type of goods G, given valuation profile v : Fin n → G → ℝ, high values r : Fin n → ℝ, and prices p : Fin n → ℝ, the auxiliary valuation pb_aux_val v r p i g of good g for agent i : Fin n equals p i if v i g = r i and 1 otherwise.
-/

open Classical in
/-- Auxiliary valuation where high goods take value p i and low goods take value 1. -/
noncomputable def pb_aux_val {n : ℕ} {G : Type*}
    (v : Fin n → G → ℝ) (r : Fin n → ℝ) (p : Fin n → ℝ) (i : Fin n) (g : G) : ℝ := if v i g = r i then p i else 1
