import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonOutcome

/-!
# ComparisonGraph

Topic: np_completeness   Node: c0267afc3126

Provenance: formalization of a published result. Source: scout/2612-29353-programmable-polynomial-graphs-np-completeness-of-andreev-s.md:520

A structure ComparisonGraph bundling a finite vertex type V with decidable equality, a finite edge type E, endpoint maps src : E → V and tgt : E → V, two distinct anchor vertices anchor_u and anchor_v in V with anchor_u ≠ anchor_v, and a function allowed : E → Set ComparisonOutcome assigning to each edge a set of allowed comparison outcomes.
-/

/-- A comparison graph consists of a finite vertex type, finite edge type, endpoint maps, two distinct anchor vertices, and an edge-labeling function assigning to each edge a set of allowed comparison outcomes. -/
structure ComparisonGraph where
  V : Type
  [fintypeV : Fintype V]
  [decV : DecidableEq V]
  E : Type
  [fintypeE : Fintype E]
  src : E → V
  tgt : E → V
  anchor_u : V
  anchor_v : V
  anchor_ne : anchor_u ≠ anchor_v
  allowed : E → Set ComparisonOutcome
