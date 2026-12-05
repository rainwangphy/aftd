import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalkWitness

/-!
# finite_walk_witnessed_up_steps

Topic: combinatorics   Node: f1c3d6916d52

Provenance: formalization of a published result. Source: arXiv:2612.03291, Section 7

Given a walk u : Fin (N + 1) → ℤ of length N, finite_walk_witnessed_up_steps u is the Finset (Fin N) of step indices t : Fin N such that u t.succ = u t.castSucc + 1 and there exists some s : Fin (N + 1) such that finite_walk_witness u s t.
-/

open Classical in
/-- The set of witnessed up-steps of a finite walk u of length N. -/
noncomputable def finite_walk_witnessed_up_steps {N : ℕ} (u : Fin (N + 1) → ℤ) : Finset (Fin N) := Finset.filter (fun t => u t.succ = u t.castSucc + 1 ∧ ∃ s : Fin (N + 1), finite_walk_witness u s t) Finset.univ
