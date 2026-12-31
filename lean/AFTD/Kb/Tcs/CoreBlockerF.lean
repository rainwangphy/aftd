import AFTD.Prelude

/-!
# core_blocker_f

Topic: graphs   Node: 73cde77d2ed2

Provenance: formalization of a published result. Source: arXiv:2612.46422 Section 2.2

The function f(k) = k * ⌈k/2⌉, where ⌈k/2⌉ is represented by (k + 1) / 2 in integer arithmetic.
-/

/-- The blocker bound function f(k) = k * ⌈k/2⌉. -/
def core_blocker_f (k : ℕ) : ℕ := k * ((k + 1) / 2)
