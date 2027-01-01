import AFTD.Prelude

/-!
# max_good_outside

Topic: fair_division   Node: a2180b033a3b

Provenance: formalization of a published result. Source: arXiv:2612.48210 Section 2

For a natural number m, valuation u : Fin m → ℝ, and bundle S : Finset (Fin m), max_good_outside u S is the fold of max with base 0 over (Finset.univ \ S) applied to u, equal to the maximum of {0} ∪ {u(o) | o ∈ Fin m \ S}.
-/

/-- Maximum value of a good outside bundle S (0 if none exists). -/
def max_good_outside {m : ℕ} (u : Fin m → ℝ) (S : Finset (Fin m)) : ℝ := (Finset.univ \ S).fold max 0 u
