import AFTD.Prelude

/-!
# is_circle_orthogonal_poly

Topic: classical_mechanics   Node: 73ec7c39fa99

Provenance: formalization of a published result. Source: OP-3852

Given period p and offsets d, is_circle_orthogonal_poly p d r Phi states that Phi is a monic complex polynomial of degree r orthogonal to all lower powers z^k (for 0 ≤ k < r) on the points z_a = exp(2πi(a+d_a)/p) with weights 1/|P'(z_a)|.
-/

/-- A monic polynomial on the circle is orthogonal to lower degrees for weights 1/|P'(z_a)|. -/
def is_circle_orthogonal_poly (p : ℕ) (d : Fin p → ℝ) (r : ℕ) (Phi : Polynomial ℂ) : Prop :=
  Phi.Monic ∧ Phi.natDegree = r ∧
  ∀ k < r, ∑ a : Fin p,
    ((∏ b ∈ Finset.univ.erase a, ‖Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℝ) + d a) / (p : ℝ)) -
      Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℝ) + d b) / (p : ℝ))‖)⁻¹ : ℂ) *
    Phi.eval (Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℝ) + d a) / (p : ℝ))) *
    star ((Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℝ) + d a) / (p : ℝ))) ^ k) = 0
