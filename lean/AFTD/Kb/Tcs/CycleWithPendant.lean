import AFTD.Prelude

/-!
# cycle_with_pendant

Topic: graphs   Node: 237675fa08d0

Provenance: formalization of a published result. Source: arXiv:2612.03131, Section 1

For natural numbers n ≥ 1 and k, cycle_with_pendant n k is the simple graph on vertex set Fin k ⊕ Fin n consisting of an n-cycle on Fin n and k pendant edges each joining a leaf in Fin k to vertex 0 (the centre) in Fin n.
-/

/-- The graph C_n^k consisting of an n-cycle with k pendant edges attached to vertex 0 (the centre). -/
def cycle_with_pendant (n k : ℕ) [NeZero n] : SimpleGraph (Fin k ⊕ Fin n) where
  Adj
    | .inl _, .inl _ => False
    | .inl _, .inr y => y = 0
    | .inr x, .inl _ => x = 0
    | .inr x, .inr y => (SimpleGraph.cycleGraph n).Adj x y
  symm := ⟨by
    rintro (i | x) (j | y) h
    · contradiction
    · exact h
    · exact h
    · exact (SimpleGraph.cycleGraph n).adj_symm h⟩
  loopless := ⟨by
    rintro (i | x) h
    · contradiction
    · exact (SimpleGraph.cycleGraph n).loopless.irrefl x h⟩
