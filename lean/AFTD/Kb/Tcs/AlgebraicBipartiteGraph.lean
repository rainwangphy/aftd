import AFTD.Prelude

/-!
# algebraic_bipartite_graph

Topic: graphs   Node: d7d332ebe415

Provenance: formalization of a published result. Source: arXiv:2611.32201:130-137

The algebraic bipartite graph $\Lambda_{k, R}$ with left vertices $\{l \in R^{k+1} \mid l_1 = l_2 \text{ if } 2 \le k\}$ and right vertices $\{r \in R^{k+1} \mid r_1 = 0 \text{ if } 1 \le k\}$, where a left vertex $l$ and a right vertex $r$ are adjacent if and only if for all $2 \le i \le k$, $l_i + r_i = r_0 l_{i-2}$ when $i \equiv 2, 3 \pmod 4$ and $l_i + r_i = l_0 r_{i-2}$ when $i \equiv 0, 1 \pmod 4$.
-/

/-- The algebraic bipartite graph Lambda_{k, R} on L_k + R_k. -/
def algebraic_bipartite_graph (k : ℕ) (R : Type*) [CommRing R] :
    SimpleGraph ({ l : Fin (k + 1) → R // ∀ (h : 2 ≤ k), l ⟨1, by omega⟩ = l ⟨2, by omega⟩ } ⊕
                 { r : Fin (k + 1) → R // ∀ (h : 1 ≤ k), r ⟨1, by omega⟩ = 0 }) := {
  Adj := fun
    | .inl l, .inr r | .inr r, .inl l =>
      ∀ (i : ℕ) (hi : 2 ≤ i) (hik : i ≤ k),
        if i % 4 = 2 ∨ i % 4 = 3 then
          l.1 ⟨i, by omega⟩ + r.1 ⟨i, by omega⟩ = r.1 ⟨0, by omega⟩ * l.1 ⟨i - 2, by omega⟩
        else
          l.1 ⟨i, by omega⟩ + r.1 ⟨i, by omega⟩ = l.1 ⟨0, by omega⟩ * r.1 ⟨i - 2, by omega⟩
    | _, _ => False
  symm := ⟨by
    intro u v h
    rcases u with l | r <;> rcases v with l' | r'
    · contradiction
    · exact h
    · exact h
    · contradiction⟩
  loopless := ⟨by
    intro u h
    rcases u with l | r <;> exact h⟩
}
