import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# IsTrigPolyDeg

Topic: combinatorics   Node: 5622351c524f

Provenance: helper lemma. step towards planar_distance_potential_uniform_stability

A function of a real angle is a trigonometric polynomial of degree at most p if it is a finite complex linear combination of the exponentials e^{i m θ} with integer frequencies m between −p and p.
-/

/-- A complex-valued function of a real angle is a trigonometric polynomial of degree at most p. -/
def IsTrigPolyDeg (p : ℕ) (f : ℝ → ℂ) : Prop := ∃ c : ℤ → ℂ, ∀ θ : ℝ,
    f θ = ∑ m ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
      c m * Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)
