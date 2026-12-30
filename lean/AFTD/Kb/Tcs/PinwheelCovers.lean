import AFTD.Prelude

/-!
# pinwheel_covers

Topic: combinatorics   Node: 1edd25003856

Provenance: formalization of a published result. Source: arXiv:2612.45509 Section 2, Definition 2.1

An instance of m agents with period function a covers N consecutive slots if there exists an assignment f from Fin N to Fin m such that any two distinct slots t < u with f(t) = f(u) satisfy u - t ≥ a(f(t)).
-/

/-- An instance covers N consecutive slots if there is an assignment of slots to agents respecting all period constraints. -/
def pinwheel_covers {m : ℕ} (a : Fin m → ℕ) (N : ℕ) : Prop := ∃ f : Fin N → Fin m, ∀ t u : Fin N, t < u → f t = f u → a (f t) ≤ (u : ℕ) - (t : ℕ)
