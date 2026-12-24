import AFTD.Prelude
import AFTD.Kb.Tcs.HasStar

/-!
# star_number

Topic: learning   Node: 4f5ee9834b6f

Provenance: formalization of a published result. Source: arXiv:2612.37345 Shattering, Stars, and Thresholds, Section 1.1

The star number of a concept class H ⊆ {0,1}^X is the supremum in ℕ∞ of the orders q of stars contained in H.
-/

/-- The star number of a concept class, defined as the supremum in ℕ∞ of the orders of stars it contains. -/
noncomputable def star_number {X : Type*} (H : Set (X → Bool)) : ℕ∞ := ⨆ (q : ℕ) (_ : has_star H q), (q : ℕ∞)
