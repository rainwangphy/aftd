import AFTD.Prelude

/-!
# cycle_pendant_star

Topic: graphs   Node: a691612a4690

Provenance: formalization of a published result. Source: Discrete Appl. Math. 156 (2008) 2440-2447: Unicyclic graphs with minimum Kirchhoff index

The unicyclic graph S(n,g) on Fin (n - g) ⊕ Fin g obtained from the cycle graph on g vertices by attaching n - g pendant leaves to cycle vertex 0.
-/

/-- The unicyclic pendant star graph S(n,g) with n-g leaves attached at vertex 0 of a g-cycle. -/
def cycle_pendant_star (n g : ℕ) : SimpleGraph (Fin (n - g) ⊕ Fin g) where
  Adj
    | .inl _, .inl _ => False
    | .inl _, .inr v => v.val = 0
    | .inr u, .inl _ => u.val = 0
    | .inr u, .inr v => (SimpleGraph.cycleGraph g).Adj u v
  symm := ⟨by
    rintro (i | u) (j | v) h
    · contradiction
    · exact h
    · exact h
    · exact (SimpleGraph.cycleGraph g).adj_symm h⟩
  loopless := ⟨by
    rintro (i | v) h
    · exact h
    · exact (SimpleGraph.cycleGraph g).loopless.irrefl v h⟩
