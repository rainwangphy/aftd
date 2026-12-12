import AFTD.Prelude

/-!
# pure_clock_adj

Topic: data_structures   Node: b0850d984655

Provenance: formalization of a published result. Source: arXiv:2612.15821 §6.6

In a back-reference graph on Fin n with period P and displacement function J : ℕ → ℕ, the pure clock adjacency relation has a directed edge from u to v if and only if 0 < u.val and either v.val = u.val - 1 or v.val = u.val - J (u.val % P).
-/

/-- Directed adjacency relation of a pure clock back-reference graph on Fin n with period P and displacement vector J. -/
def pure_clock_adj (n : ℕ) (P : ℕ) (J : ℕ → ℕ) (u v : Fin n) : Prop := 0 < u.val ∧ (v.val = u.val - 1 ∨ v.val = u.val - J (u.val % P))
