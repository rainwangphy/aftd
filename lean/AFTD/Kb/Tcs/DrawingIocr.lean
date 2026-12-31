import AFTD.Prelude
import AFTD.Kb.Tcs.PlaneDrawing

/-!
# drawing_iocr

Topic: graphs   Node: 5a879fe6b7f7

Provenance: formalization of a published result. Source: arXiv:2612.44886 Sec. 8, Remark 3

Given a finite simple graph G with decidable adjacency and a plane drawing D : PlaneDrawing G, drawing_iocr G D is the number of unordered pairs of non-adjacent edges (edges e, f ∈ G.edgeFinset with e ≠ f sharing no endpoint, i.e., ∀ v ∈ e, v ∉ f) that cross an odd number of times in D, computed as half the number of ordered pairs (e, f) in G.edgeFinset.offDiag satisfying this condition.
-/

/-- The number of pairs of independent edges crossing an odd number of times in a plane drawing. -/
noncomputable def drawing_iocr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : PlaneDrawing G) : ℕ :=
  open Classical in
  ((G.edgeFinset.offDiag).filter (fun ⟨e, f⟩ =>
    (∀ v ∈ e, v ∉ f) ∧
    Odd (Set.ncard ((D.arc e '' Set.Ioo 0 1) ∩ (D.arc f '' Set.Ioo 0 1))))).card / 2
