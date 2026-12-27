import AFTD.Prelude
import AFTD.Kb.Tcs.DownwardSupportFunction

/-!
# tau_covering

Topic: online_algorithms   Node: 374f07bd3a33

Provenance: formalization of a published result. Source: arXiv:2612.39816, Section 2, equation 2

For an implicit natural number m, a family ℱ : Finset (Finset (Fin m)), and a demand vector a : Fin m → ℝ, tau_covering ℱ a is the supremum over all nonnegative vectors y : Fin m → ℝ satisfying downward_support_function ℱ y ≤ 1 of the inner product ∑ i, a i * y i.
-/

/-- Fractional covering value tau_F(a) via LP dual. -/
noncomputable def tau_covering {m : ℕ} (ℱ : Finset (Finset (Fin m))) (a : Fin m → ℝ) : ℝ :=
  sSup { v : ℝ | ∃ y : Fin m → ℝ, (∀ i, 0 ≤ y i) ∧ downward_support_function ℱ y ≤ 1 ∧ v = ∑ i, a i * y i }
