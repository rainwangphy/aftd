import AFTD.Prelude
import AFTD.Kb.Tcs.HasAltitudeAtMost

/-!
# altitude

Topic: graphs   Node: 55daebd5311a

Provenance: formalization of a published result. Source: arXiv:2612.43876 Section 1

The altitude f(G) of a simple graph G with a finite edge set is the infimum in ℕ of all natural numbers k such that G has altitude at most k.
-/

/-- The altitude f(G) of a graph G with finite edge set, defined as the minimum k such that G has altitude at most k. -/
noncomputable def altitude {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] : ℕ := sInf {k : ℕ | hasAltitudeAtMost G k}
