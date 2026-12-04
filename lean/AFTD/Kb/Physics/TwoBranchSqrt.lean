import AFTD.Prelude
import AFTD.Kb.Physics.TwoBranchGramSqrt

/-!
# two_branch_sqrt

Topic: quantum_mechanics   Node: fe77ef9862d2

Provenance: helper lemma. step towards op_2949_ccz_flower_perfect_negativity_limit

The explicit candidate square root of MᴴM where M = two_branch_partial_transpose a b: N(u,v) = ((√(p+r)+√(p-r))/2 if u.1 = v.1 else (√(p+r)-√(p-r))/2) * Q(u.2,v.2), with Q = two_branch_gram_sqrt.
-/

/-- Candidate positive semidefinite square root of the two-branch partial-transpose Gram matrix, built from the central 2x2 square root and the petal-side square root. -/
noncomputable def two_branch_sqrt {V : Type*} (a b : V → ℝ) (p r : ℝ) :
    Matrix (Fin 2 × V) (Fin 2 × V) ℂ := Matrix.of (fun u v =>
    (((if u.1 = v.1 then (Real.sqrt (p + r) + Real.sqrt (p - r)) / 2
       else (Real.sqrt (p + r) - Real.sqrt (p - r)) / 2 : ℝ)) : ℂ) *
    two_branch_gram_sqrt a b p r u.2 v.2)
