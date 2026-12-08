import AFTD.Prelude
import AFTD.Kb.Tcs.CycleRankCoreOrder

/-!
# cycle_rank_core_deficit

Topic: graphs   Node: 6b049d0fa445

Provenance: formalization of a published result. Source: OP-3187; arXiv:2611.34295

For a natural number k, cycle_rank_core_deficit k is the natural number (cycle_rank_core_order k - 1) * (cycle_rank_core_order k - 2) / 2 - k under natural number truncated subtraction and integer division.
-/

/-- Edge deficit (p - 1)(p - 2)/2 - k for the minimal core order p. -/
def cycle_rank_core_deficit (k : ℕ) : ℕ := (cycle_rank_core_order k - 1) * (cycle_rank_core_order k - 2) / 2 - k
