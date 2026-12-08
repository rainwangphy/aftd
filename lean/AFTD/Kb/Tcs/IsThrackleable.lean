import AFTD.Prelude
import AFTD.Kb.Tcs.IsProperCrossingAt

/-!
# IsThrackleable

Topic: graphs   Node: 04bf0c3f5e48

Provenance: formalization of a published result. Source: arXiv:2612.06932 (Decagon pairs and an improved upper bound for thrackleable graphs), Sec. 1: 'a thrackle is a drawing of a finite simple graph in the plane in which any two edges meet exactly once, at a common endpoint or at a proper crossing'; the Lean spells out the drawing (simple arcs, proper crossing via IsProperCrossingAt)

For a simple graph G on a vertex type V (any type; no finiteness or decidability is assumed), IsThrackleable G is the proposition that G has a thrackle drawing in the plane ℝ × ℝ: there exist a map pos : V → ℝ × ℝ and a map arc : Sym2 V → ℝ → ℝ × ℝ (one parametrised curve for each unordered pair; only its values on the closed interval Set.Icc 0 1 are used) such that the following three conditions hold, in this order. (1) pos is injective. (2) For every e ∈ G.edgeSet: arc e is continuous on Set.Icc 0 1; arc e is injective on Set.Icc 0 1; there exist u v with e = s(u, v), arc e 0 = pos u and arc e 1 = pos v; and every vertex w with pos w in the image arc e '' Set.Icc 0 1 is an element of e. (3) For all e ∈ G.edgeSet and f ∈ G.edgeSet with e ≠ f there is a point p such that (arc e '' Set.Icc 0 1) ∩ (arc f '' Set.Icc 0 1) = {p} and, either there is a vertex w with w ∈ e, w ∈ f and p = pos w, or IsProperCrossingAt (arc e '' Set.Icc 0 1) (arc f '' Set.Icc 0 1) p holds. In words: vertices are distinct points, every edge is a simple arc joining its two endpoints and passing through no other vertex, and any two distinct edges meet in exactly one point, which is a common endpoint or a proper crossing.
-/

def IsThrackleable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (pos : V → ℝ × ℝ) (arc : Sym2 V → ℝ → ℝ × ℝ),
    Function.Injective pos ∧
    (∀ e ∈ G.edgeSet, ContinuousOn (arc e) (Set.Icc 0 1) ∧ Set.InjOn (arc e) (Set.Icc 0 1) ∧
      (∃ u v, e = s(u, v) ∧ arc e 0 = pos u ∧ arc e 1 = pos v) ∧
      ∀ w, pos w ∈ arc e '' Set.Icc 0 1 → w ∈ e) ∧
    (∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f →
      ∃ p, arc e '' Set.Icc 0 1 ∩ arc f '' Set.Icc 0 1 = {p} ∧
        ((∃ w, w ∈ e ∧ w ∈ f ∧ p = pos w) ∨
          IsProperCrossingAt (arc e '' Set.Icc 0 1) (arc f '' Set.Icc 0 1) p))
