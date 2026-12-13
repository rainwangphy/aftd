import AFTD.Prelude

/-!
# schatten_power

Topic: quantum   Node: b8ca2147cb54

Provenance: formalization of a published result. Source: arXiv:2612.15316:748

For any complex square matrix H and real exponent p, the Schatten p-power Tr|H|^p is the sum of |lambda_i|^p over all eigenvalues lambda_i of H with multiplicity when H is Hermitian, and 0 when H is not Hermitian.
-/

/-- Schatten p-power Tr|H|^p of a complex matrix H, equal to the sum of |lambda|^p over eigenvalues when H is Hermitian, and 0 otherwise. -/
noncomputable def schatten_power {d : Type*} [Fintype d] [DecidableEq d] (H : Matrix d d ℂ) (p : ℝ) : ℝ :=
  if h : H.IsHermitian then ∑ i : d, |h.eigenvalues i| ^ p else 0
