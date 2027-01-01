import AFTD.Prelude

/-!
# dps_respects_nat

Topic: algorithms   Node: a3af1fbda446

Provenance: formalization of a published result. Source: arXiv:2612.50921 Definition 1.1, Definition 1.2 (scout/2612-50921-better-perpetual-scheduling-5-4-approximate-bamboo-garden-t.md:451, 468)

A schedule S : ℕ → Set E respects frequencies f : E → ℕ if every edge e occurs at least once in any f(e) consecutive days: for all t ∈ ℕ, there is s with t ≤ s < t + f(e) and e ∈ S(s).
-/

/-- A schedule S : ℕ → Set E respects frequencies f if every edge occurs in any f(e) consecutive days. -/
def dps_respects_nat {E : Type*} (S : ℕ → Set E) (f : E → ℕ) : Prop := ∀ e, ∀ t : ℕ, ∃ s, t ≤ s ∧ s < t + f e ∧ e ∈ S s
