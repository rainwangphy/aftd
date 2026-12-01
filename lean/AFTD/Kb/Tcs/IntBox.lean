import AFTD.Prelude

/-!
# IntBox

Topic: graphs   Node: 7d961ba65b48

Provenance: formalization of a published result. Source: arXiv:2611.36548 Section 2, Definition 3

A box in ℤ^k is a product of k non-empty integer intervals [lo i, hi i] with lo i ≤ hi i.
-/

/-- A box in ℤ^k defined by coordinate-wise intervals [lo i, hi i]. -/
structure IntBox (k : ℕ) where
  lo : Fin k → ℤ
  hi : Fin k → ℤ
  hle : ∀ i, lo i ≤ hi i
