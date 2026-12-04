import AFTD.Prelude

/-!
# two_branch_gram

Topic: quantum_mechanics   Node: 4de634e44ef7

Provenance: helper lemma. step towards op_2949_ccz_flower_perfect_negativity_limit

The Gram-type matrix S(x,y) = a x * a y + b x * b y of the two branch vectors; it is the reduced state on the petal side of the rank-one pure state.
-/

/-- The petal-side reduced matrix a aᵀ + b bᵀ of the two branch vectors. -/
noncomputable def two_branch_gram {V : Type*} (a b : V → ℝ) : Matrix V V ℂ := Matrix.of (fun x y => ((a x * a y + b x * b y : ℝ) : ℂ))
