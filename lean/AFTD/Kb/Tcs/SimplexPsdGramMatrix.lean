import AFTD.Prelude

/-!
# simplex_psd_gram_matrix

Topic: combinatorics   Node: fe88f826e578

Provenance: formalization of a published result. Source: arXiv:2612.41028, Eq. (12)

The q × q real symmetric matrix M with entries M_{r,s} = E_F / q^2 + (β*k / q)*(δ_{r,s} - 1/q) for r, s ∈ {0, ..., q-1}.
-/

/-- The q × q Gram lift matrix with entries E_F / q^2 + (β*k / q)*(δ_{r,s} - 1/q). -/
noncomputable def simplex_psd_gram_matrix (q : ℕ) (E_F β k : ℝ) : Matrix (Fin q) (Fin q) ℝ := fun r s => E_F / (q : ℝ)^2 + (β * k / (q : ℝ)) * ((if r = s then (1 : ℝ) else 0) - 1 / (q : ℝ))
