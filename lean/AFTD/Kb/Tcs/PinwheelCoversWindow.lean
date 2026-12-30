import AFTD.Prelude

/-!
# pinwheel_covers_window

Topic: combinatorics   Node: 042d92d403fd

Provenance: formalization of a published result. Source: arXiv:2612.45509 Def 2.1

An instance of m agents with period function a covers a window of N consecutive slots if there is an assignment of agents to slots in Fin N such that any two distinct slots assigned to the same agent are separated by at least that agent's period.
-/

/-- A finite window of N consecutive slots is covered by m agents with periods a if some schedule assigns each slot an agent while respecting all periods. -/
def pinwheel_covers_window {m : ℕ} (a : Fin m → ℕ) (N : ℕ) : Prop := ∃ f : Fin N → Fin m, ∀ t u : Fin N, t < u → f t = f u → a (f t) ≤ u.val - t.val
