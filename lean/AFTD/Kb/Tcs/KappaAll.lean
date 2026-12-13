import AFTD.Prelude
import AFTD.Kb.Tcs.IsKLineFree

/-!
# kappa_all

Topic: combinatorics   Node: 357b65d75579

Provenance: formalization of a published result. Source: arXiv:2612.00469 Sec. 1

For natural numbers t and r, the unrestricted bracket ceiling κ_all(t, r) is the supremum of all natural numbers K such that for every dimension n ≥ 1, there exists an r-colouring C : (Fin n → Fin t) → Fin r that is K-line-free.
-/

/-- The unrestricted bracket ceiling kappa_all(t, r) for Hales-Jewett numbers. -/
noncomputable def kappa_all (t r : ℕ) : ℕ := sSup {K : ℕ | ∀ n : ℕ, 1 ≤ n → ∃ C : (Fin n → Fin t) → Fin r, is_k_line_free K C}
