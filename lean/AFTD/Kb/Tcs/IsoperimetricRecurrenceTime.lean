import AFTD.Prelude
import AFTD.Kb.Tcs.IsoperimetricRecurrenceSeq

/-!
# isoperimetricRecurrenceTime

Topic: combinatorics   Node: 6420637d0428

Provenance: formalization of a published result. Source: arXiv:2612.06458 Sec. 2, Thm. 1

The isoperimetric recurrence time T(G) of a finite graph G is the minimum t ≥ 1 such that isoperimetricRecurrenceSeq G (t - 1) = Fintype.card V.
-/

/-- The isoperimetric recurrence time T(G), the minimum t ≥ 1 such that x_t = |V|. -/
noncomputable def isoperimetricRecurrenceTime {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ isoperimetricRecurrenceSeq G (t - 1) = Fintype.card V}
