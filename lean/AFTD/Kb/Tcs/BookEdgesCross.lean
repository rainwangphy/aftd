import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# book_edges_cross

Topic: graphs   Node: 1a68733fe3e7

Provenance: formalization of a published result. Source: arXiv:2612.44632 Sec. 1.1

Given a natural number n and two unordered edges e₁, e₂ : Sym2 (Fin n), book_edges_cross e₁ e₂ is the proposition that there exist vertices u < x < v < y in Fin n such that e₁ = s(u, v) and e₂ = s(x, y), or e₁ = s(x, y) and e₂ = s(u, v).
-/

/-- Two unordered edges in Sym2 (Fin n) cross in a book drawing if their four endpoints alternate along the spine order. -/
def book_edges_cross {n : ℕ} (e₁ e₂ : Sym2 (Fin n)) : Prop := ∃ u v x y : Fin n, u < x ∧ x < v ∧ v < y ∧
    ((e₁ = s(u, v) ∧ e₂ = s(x, y)) ∨ (e₁ = s(x, y) ∧ e₂ = s(u, v)))
