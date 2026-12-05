import AFTD.Prelude

/-!
# finite_walk

Topic: combinatorics   Node: ac7005540044

Provenance: formalization of a published result. Source: arXiv:2612.03291, Section 7

A finite walk of length N is a sequence u : Fin (N + 1) → ℤ such that for each step t < N, the consecutive value u (t + 1) is either u t + 1 or u t - 1.
-/

/-- A finite walk of length N with step differences in {+1, -1}. -/
def finite_walk (N : ℕ) (u : Fin (N + 1) → ℤ) : Prop := ∀ t : Fin N, u t.succ = u t.castSucc + 1 ∨ u t.succ = u t.castSucc - 1
