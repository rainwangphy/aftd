import AFTD.Prelude

/-!
# modularZeroTest

Topic: circuits   Node: 85ef7d50519c

Provenance: formalization of a published result. Source: arXiv:2611.32163 Section 4

The real-valued modular zero test: for a natural number m and integer z, modularZeroTest m z returns the real number 1 if (m : ℤ) ∣ z, and the real number 0 otherwise.
-/

/-- The modular zero test δ_m(z) equals 1 if z ≡ 0 (mod m) and 0 otherwise. -/
def modularZeroTest (m : ℕ) (z : ℤ) : ℝ := if (m : ℤ) ∣ z then 1 else 0
