import AFTD.Prelude

/-!
# CoverageStatus

Topic: online_algorithms   Node: b8dba09bcb97

Provenance: formalization of a published result. Source: arXiv:2612.35875, Section 4

The status of a column at a height in First-Fit coloring: covered (C), supported (S), or quiet (Q).
-/

/-- The status of a column: covered, supported, or quiet. -/
inductive CoverageStatus : Type | C : CoverageStatus
  | S : CoverageStatus
  | Q : CoverageStatus
  deriving DecidableEq, Repr
