import AFTD.Prelude

/-!
# hales_jewett_number

Topic: combinatorics   Node: f6d27ef4f30b

Provenance: formalization of a published result. Source: Hales and Jewett (1963); arXiv:2612.00469 Section 1

The Hales-Jewett number HJ(t, r) is the least integer N ≥ 1 such that every r-colouring of the hypercube (Fin N → Fin t) contains a monochromatic combinatorial line.
-/

/-- The Hales-Jewett number HJ(t, r) is the least integer N ≥ 1 such that every r-colouring of (Fin N → Fin t) contains a monochromatic combinatorial line. -/
noncomputable def hales_jewett_number (t r : ℕ) : ℕ := sInf {N : ℕ | 1 ≤ N ∧ ∀ C : (Fin N → Fin t) → Fin r, ∃ l : Combinatorics.Line (Fin t) (Fin N), l.IsMono C}
