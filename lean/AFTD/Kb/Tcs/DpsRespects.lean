import AFTD.Prelude

/-!
# dps_respects

Topic: algorithms   Node: 6e39334bd06c

Provenance: formalization of a published result. Source: arXiv:2612.50921 Appendix D.2 (scout/2612-50921-better-perpetual-scheduling-5-4-approximate-bamboo-garden-t.md:3995)

A schedule S : ℤ → Set E respects frequencies f : E → ℕ if every edge e occurs at least once in any f(e) consecutive days: for all t ∈ ℤ, there is s with t ≤ s < t + f(e) and e ∈ S(s).
-/

/-- A schedule S : ℤ → Set E respects frequencies f if every edge occurs in any f(e) consecutive days. -/
def dps_respects {E : Type*} (S : ℤ → Set E) (f : E → ℕ) : Prop := ∀ e, ∀ t : ℤ, ∃ s, t ≤ s ∧ s < t + f e ∧ e ∈ S s
