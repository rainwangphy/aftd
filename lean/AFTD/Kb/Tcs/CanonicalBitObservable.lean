import AFTD.Prelude
import AFTD.Kb.Tcs.CliffordP0

/-!
# canonicalBitObservable

Topic: quantum   Node: 5939e2e538b8

Provenance: formalization of a published result. Source: arXiv:2612.05055 Eq. (27)

For a natural number n and index i : Fin n, the canonical Clifford bit observable is the (Fin n → Bool) × (Fin n → Bool) complex matrix defined by (1 / (Real.sqrt (1 - 1 / (n : ℝ)) : ℂ)) • (cliffordP0 n * Matrix.diagonal (fun x => if x i then (-1 : ℂ) else 1) * cliffordP0 n).
-/

/-- The canonical Clifford bit observable (1 / sqrt(1 - 1/n)) • (P_0 * D_i * P_0) for decoding the i-th bit. -/
noncomputable def canonicalBitObservable (n : ℕ) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (1 / (Real.sqrt (1 - 1 / (n : ℝ)) : ℂ)) •
    (cliffordP0 n * Matrix.diagonal (fun x => if x i then (-1 : ℂ) else 1) * cliffordP0 n)
