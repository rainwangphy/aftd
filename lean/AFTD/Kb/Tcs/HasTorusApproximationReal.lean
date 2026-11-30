import AFTD.Prelude
import AFTD.Kb.Tcs.DegreeSpace
import AFTD.Kb.Tcs.TorusDistance

/-!
# HasTorusApproximationReal

Topic: circuits   Node: 4b0f54b8b06c

Provenance: formalization of a published result. Source: arXiv:2611.32163 Definition 8

For a real-valued Boolean function f : (Fin n → Bool) → ℝ, natural degree d, and error ε : ℝ, HasTorusApproximationReal f d ε asserts the existence of a multilinear polynomial P in degreeSpace ℝ (Fin n) d such that torusDistance (P x - f x) ≤ ε for all x : Fin n → Bool.
-/

/-- Predicate asserting that a real-valued Boolean function f admits a torus approximation of degree at most d with error ε. -/
def HasTorusApproximationReal {n : ℕ} (f : (Fin n → Bool) → ℝ) (d : ℕ) (ε : ℝ) : Prop := ∃ P : (Fin n → Bool) → ℝ,
    P ∈ degreeSpace (K := ℝ) (Fin n) d ∧
    ∀ x, torusDistance (P x - f x) ≤ ε
