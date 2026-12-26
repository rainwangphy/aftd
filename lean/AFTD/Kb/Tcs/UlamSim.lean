import AFTD.Prelude

/-!
# ulam_sim

Topic: algorithms   Node: d802ab7f8ca9

Provenance: formalization of a published result. Source: arXiv:2612.40672:184

The normalized Ulam similarity Sim(π, σ) = LCS(π, σ)/n of two permutations π, σ of Fin n.
-/

/-- Normalized Ulam similarity Sim(π, σ) = LCS(π, σ)/n of two permutations of Fin n. -/
noncomputable def ulam_sim (n : ℕ) (π σ : Equiv.Perm (Fin n)) : ℝ := ((Finset.sup (Finset.filter (fun (A : Finset (Fin n)) =>
    ∀ x ∈ A, ∀ y ∈ A, (π.symm x < π.symm y ↔ σ.symm x < σ.symm y)) Finset.univ) Finset.card : ℕ) : ℝ) / (n : ℝ)
