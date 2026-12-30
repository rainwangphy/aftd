import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelRulerExactLifetime

/-!
# pinwheel_ruler_not_covers_two_pow

Topic: combinatorics   Node: b3d134058235

Provenance: formalization of a published result. Source: arXiv:2612.45509 Corollary 4.2(c)

For every natural number k, there does not exist any schedule assignment f : Fin (2^k) → Fin k such that for all slots t < u in Fin (2^k) with f(t) = f(u), the difference u - t is at least 2^(f(t)) + 1.
-/

/-- The ruler instance F_k cannot cover 2^k consecutive slots. -/
theorem pinwheel_ruler_not_covers_two_pow (k : ℕ) : ¬ ∃ f : Fin (2 ^ k) → Fin k, ∀ t u : Fin (2 ^ k), t < u → f t = f u → 2 ^ (f t : ℕ) + 1 ≤ (u : ℕ) - (t : ℕ) := pinwheel_ruler_exact_lifetime_not_covers_two_pow k
