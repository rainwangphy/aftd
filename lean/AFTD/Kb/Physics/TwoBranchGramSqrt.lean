import AFTD.Prelude

/-!
# two_branch_gram_sqrt

Topic: quantum_mechanics   Node: 5d4f3594ede8

Provenance: helper lemma. step towards op_2949_ccz_flower_perfect_negativity_limit

The explicit positive semidefinite square root of S(x,y) = a x * a y + b x * b y in the non-degenerate case: Q = (1/(2√(p+r))) (a+b)(a+b)ᵀ + (1/(2√(p-r))) (a-b)(a-b)ᵀ, where p = ‖a‖² = ‖b‖² and r = ⟨a,b⟩.
-/

/-- Explicit square root of the petal-side Gram matrix, written in the orthogonal directions a+b and a-b. -/
noncomputable def two_branch_gram_sqrt {V : Type*} (a b : V → ℝ) (p r : ℝ) : Matrix V V ℂ := Matrix.of (fun x y =>
    (((1 / (2 * Real.sqrt (p + r))) * ((a x + b x) * (a y + b y)) +
      (1 / (2 * Real.sqrt (p - r))) * ((a x - b x) * (a y - b y)) : ℝ) : ℂ))
