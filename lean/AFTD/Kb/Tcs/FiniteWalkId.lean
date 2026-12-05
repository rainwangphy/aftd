import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk

/-!
# finite_walk_id

Topic: combinatorics   Node: beaf4e0445e3

Provenance: helper lemma. arXiv:2612.03291, Section 7

The identity function u(i) = i on Fin (N + 1) is a finite walk of length N.
-/

/-- The identity walk is a finite walk. -/
theorem finite_walk_id (N : ℕ) : finite_walk N (fun i => (i.val : ℤ)) := by
  intro t
  left
  simp [Fin.val_succ]
