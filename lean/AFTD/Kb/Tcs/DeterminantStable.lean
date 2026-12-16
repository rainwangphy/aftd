import AFTD.Prelude
import AFTD.Kb.Tcs.PartitionMatrix
import AFTD.Kb.Tcs.PosetNonemptyOrderIsoOfCardOrderHomEqOfConnected

/-!
# DeterminantStable

Topic: combinatorics   Node: 147f6ec32592

Provenance: formalization of a published result. Source: arXiv:2612.21051, Theorems 4.2 and 5.1

For a function μ : Setoid (Fin 4) → ℝ, DeterminantStable μ asserts that for every natural number m, every tuple of vectors v : Fin m → Fin 4 → ℂ, and every tuple of complex numbers z : Fin m → ℂ such that 0 < (z j).im for all j : Fin m, the sum over all π : Setoid (Fin 4) of (μ π : ℂ) * ((1 : Matrix (Fin 4) (Fin 4) ℂ) + partitionMatrix π * (∑ j : Fin m, z j • Matrix.vecMulVec (v j) (star (v j)))).det is nonzero.
-/

/-- Determinant stability condition for a probability distribution μ : Setoid (Fin 4) → ℝ. -/
def DeterminantStable (μ : Setoid (Fin 4) → ℝ) : Prop := open scoped Matrix BigOperators in
  ∀ (m : ℕ) (v : Fin m → Fin 4 → ℂ) (z : Fin m → ℂ),
    (∀ j : Fin m, 0 < (z j).im) →
    ∑ π : Setoid (Fin 4), (μ π : ℂ) *
      ((1 : Matrix (Fin 4) (Fin 4) ℂ) + partitionMatrix π *
        (∑ j : Fin m, z j • Matrix.vecMulVec (v j) (star (v j)))).det ≠ 0
