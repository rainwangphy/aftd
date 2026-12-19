import AFTD.Prelude

/-!
# ComparisonOutcome

Topic: np_completeness   Node: ab108d16342a

Provenance: formalization of a published result. Source: scout/2612-29353-programmable-polynomial-graphs-np-completeness-of-andreev-s.md:520

The outcome of comparing two vertex colors along an edge in a comparison graph is either equality or difference.
-/

/-- The two possible comparison outcomes between colors on an edge: equality or inequality. -/
inductive ComparisonOutcome | equal
| different
deriving DecidableEq, Repr
