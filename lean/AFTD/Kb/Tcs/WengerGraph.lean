import AFTD.Prelude

/-!
# wengerGraph

Topic: graphs   Node: d5d8725b0bf5

Provenance: formalization of a published result. Source: arXiv:2612.38329 Section 1, Equation (1)

For n ≥ 1 and a field F, the Wenger graph W_n(F) is the bipartite graph with vertex classes F^{n+1} and F^{n+1}, where a point (p) is adjacent to a line [l] precisely when p_{j+1} + l_{j+1} = p_0 * l_j for all 0 ≤ j < n.
-/

/-- The Wenger graph W_n(F) on bipartite vertex set F^{n+1} ⊕ F^{n+1}. -/
def wengerGraph (n : ℕ) (F : Type*) [Field F] : SimpleGraph ((Fin (n + 1) → F) ⊕ (Fin (n + 1) → F)) := {
  Adj := fun v w => match v, w with
    | Sum.inl p, Sum.inr l => ∀ j : Fin n, p j.succ + l j.succ = p 0 * l (Fin.castSucc j)
    | Sum.inr l, Sum.inl p => ∀ j : Fin n, p j.succ + l j.succ = p 0 * l (Fin.castSucc j)
    | _, _ => False
  symm := ⟨by
    rintro (p | l) (p' | l') h
    · contradiction
    · exact h
    · exact h
    · contradiction⟩
  loopless := ⟨by
    rintro (p | l) h <;> contradiction⟩
}
