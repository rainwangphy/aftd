import AFTD.Prelude
import AFTD.Kb.Tcs.PlaneDrawing
import AFTD.Kb.Tcs.DrawingIocr

/-!
# independent_odd_crossing_number

Topic: graphs   Node: e00af96d34ff

Provenance: formalization of a published result. Source: arXiv:2612.44886 Sec. 8, Remark 3

Given a finite simple graph G with decidable adjacency, the independent odd crossing number iocr(G) is the infimum in ℕ of the set of all independent odd crossing counts drawing_iocr G D over all plane drawings D of G.
-/

/-- The independent odd crossing number iocr(G) of a graph G. -/
noncomputable def independent_odd_crossing_number {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf { k : ℕ | ∃ D : PlaneDrawing G, drawing_iocr G D = k }
