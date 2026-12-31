import AFTD.Prelude
import AFTD.Kb.Tcs.IsProperCrossingAt

/-!
# PlaneDrawing

Topic: graphs   Node: 6f2e2159d72e

Provenance: formalization of a published result. Source: arXiv:2612.44886 Sec. 9

A plane drawing of a simple graph G on vertex type V consists of an injective vertex placement pos : V → ℝ × ℝ, and for each edge e ∈ G.edgeSet a curve arc e : ℝ → ℝ × ℝ continuous and injective on Set.Icc 0 1 connecting the endpoints of e with arc e '' Set.Icc 0 1 containing no vertex position other than the endpoints of e, such that for any two distinct edges e ≠ f in G.edgeSet, their interior intersection (arc e '' Set.Ioo 0 1) ∩ (arc f '' Set.Ioo 0 1) is finite, every point p in this interior intersection is a proper crossing (IsProperCrossingAt (arc e '' Set.Icc 0 1) (arc f '' Set.Icc 0 1) p), and for any three pairwise distinct edges e, f, g in G.edgeSet, their open arcs have empty triple intersection.
-/

/-- A plane drawing of a simple graph G in ℝ² with proper edge crossings. -/
structure PlaneDrawing {V : Type*} (G : SimpleGraph V) where
  pos : V → ℝ × ℝ
  pos_injective : Function.Injective pos
  arc : Sym2 V → ℝ → ℝ × ℝ
  arc_continuous : ∀ e ∈ G.edgeSet, ContinuousOn (arc e) (Set.Icc 0 1)
  arc_injective : ∀ e ∈ G.edgeSet, Set.InjOn (arc e) (Set.Icc 0 1)
  arc_endpoints : ∀ e ∈ G.edgeSet, ∃ u v : V, e = s(u, v) ∧ arc e 0 = pos u ∧ arc e 1 = pos v
  arc_avoids_vertices : ∀ e ∈ G.edgeSet, ∀ w : V, pos w ∈ arc e '' Set.Icc 0 1 → w ∈ e
  finite_crossings : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f →
    Set.Finite ((arc e '' Set.Ioo 0 1) ∩ (arc f '' Set.Ioo 0 1))
  proper_crossings : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f → ∀ p : ℝ × ℝ,
    p ∈ (arc e '' Set.Ioo 0 1) ∩ (arc f '' Set.Ioo 0 1) →
    IsProperCrossingAt (arc e '' Set.Icc 0 1) (arc f '' Set.Icc 0 1) p
  no_triple_crossings : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, ∀ g ∈ G.edgeSet,
    e ≠ f → e ≠ g → f ≠ g →
    (arc e '' Set.Ioo 0 1) ∩ (arc f '' Set.Ioo 0 1) ∩ (arc g '' Set.Ioo 0 1) = ∅
