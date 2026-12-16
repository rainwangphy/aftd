import AFTD.Prelude
import AFTD.Kb.Tcs.IsFacetLabeling

/-!
# facet_labeling_setoid

Topic: combinatorics   Node: a0f242a09d36

Provenance: formalization of a published result. Source: arXiv:2612.21463, Section 2

Two facet labelings of a graph G are equivalent if they differ by an additive integer constant.
-/

/-- The equivalence relation on facet labelings identifying labelings that differ by an integer constant. -/
def facet_labeling_setoid {V : Type*} (G : SimpleGraph V) :
    Setoid {f : V → ℤ // is_facet_labeling G f} where
  r f g := ∃ c : ℤ, ∀ v, f.1 v = g.1 v + c
  iseqv := {
    refl := fun f => ⟨0, fun v => by omega⟩
    symm := fun {f g} ⟨c, hc⟩ => ⟨-c, fun v => by specialize hc v; omega⟩
    trans := fun {f g h} ⟨c1, hc1⟩ ⟨c2, hc2⟩ => ⟨c1 + c2, fun v => by
      specialize hc1 v
      specialize hc2 v
      omega⟩
  }
