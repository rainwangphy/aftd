import AFTD.Prelude

/-!
# finite_walk_down_steps

Topic: combinatorics   Node: 02e199929a13

Provenance: formalization of a published result. Source: arXiv:2612.03291, Section 7

Given a walk u : Fin (N + 1) → ℤ of length N, finite_walk_down_steps u is the Finset (Fin N) of step indices t : Fin N such that u t.succ = u t.castSucc - 1.
-/

open Classical in
/-- The set of down-steps of a finite walk u of length N. -/
noncomputable def finite_walk_down_steps {N : ℕ} (u : Fin (N + 1) → ℤ) : Finset (Fin N) := Finset.filter (fun t => u t.succ = u t.castSucc - 1) Finset.univ
