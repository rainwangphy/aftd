import AFTD.Prelude
import AFTD.Kb.Tcs.HasAltitudeAtLeast
import AFTD.Kb.Tcs.HasAltitudeAtMost

/-!
# isAltitude

Topic: graphs   Node: b02bcb0b4829

Provenance: formalization of a published result. Source: arXiv:2612.43876 Sec. 1

For a simple graph G with a finite edge set, the altitude of G is k if G has altitude at least k and has altitude at most k.
-/

/-- The altitude of a finite graph G is k if every edge-ordering has an increasing path of length k and some has none of length k + 1. -/
def isAltitude {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] (k : ℕ) : Prop :=
  hasAltitudeAtLeast G k ∧ hasAltitudeAtMost G k
