import AFTD.Prelude

/-!
# two_branch_partial_transpose

Topic: quantum_mechanics   Node: 840cb611ba70

Provenance: helper lemma. step towards op_2949_ccz_flower_perfect_negativity_limit

For real branch vectors a, b : V → ℝ the two-branch partial-transpose matrix is M(u,v) = g_{v.1}(u.2) * g_{u.1}(v.2) on Fin 2 × V, where g_0 = a and g_1 = b; this is the partial transpose of the rank-one pure state whose branch over the central bit c is g_c.
-/

/-- The partial transpose across a two-valued cut of the rank-one matrix of the branch vectors a, b. -/
noncomputable def two_branch_partial_transpose {V : Type*} (a b : V → ℝ) :
    Matrix (Fin 2 × V) (Fin 2 × V) ℂ := Matrix.of (fun u v => ((if v.1 = 0 then a v.2 else b v.2 : ℝ) : ℂ) *
    ((if u.1 = 0 then a u.2 else b u.2 : ℝ) : ℂ))
