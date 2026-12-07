import AFTD.Prelude
import AFTD.Kb.Tcs.IsCoolingSequence

/-!
# coolingNumber

Topic: combinatorics   Node: 6f5c5066392b

Provenance: formalization of a published result. Source: arXiv:2612.06458 Sec. 1

The cooling number CL(G) of a finite simple graph G is the supremum in ℕ of all k such that there exists a cooling sequence C : Fin (k + 1) → Finset V of length k on G.
-/

/-- The cooling number CL(G), the maximum number of rounds a cooling process can last on G. -/
noncomputable def coolingNumber {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sSup {k : ℕ | ∃ C : Fin (k + 1) → Finset V, IsCoolingSequence G k C}
