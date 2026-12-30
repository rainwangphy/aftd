import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCovers

/-!
# pinwheel_delta

Topic: combinatorics   Node: a552510b74d6

Provenance: formalization of a published result. Source: arXiv:2612.45509 Sec. 2 Table 1

For a natural number N, pinwheel_delta N is the real supremum of the densities sum_{i : Fin m} 1 / a i over all finite instances a : Fin m → ℕ of positive integer periods that cannot cover N consecutive slots.
-/

/-- The maximum density Delta(N) of a finite instance of positive integer periods that cannot cover a window of N consecutive slots. -/
noncomputable def pinwheel_delta (N : ℕ) : ℝ := sSup { D : ℝ | ∃ (m : ℕ) (a : Fin m → ℕ), (∀ i, 0 < a i) ∧ ¬ pinwheel_covers a N ∧ D = ∑ i, (1 : ℝ) / a i }
