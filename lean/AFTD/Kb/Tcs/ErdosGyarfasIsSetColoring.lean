import AFTD.Prelude

/-!
# erdos_gyarfas_is_set_coloring

Topic: combinatorics   Node: 0d0164749e21

Provenance: formalization of a published result. Source: arXiv:2612.01688, Definition 1

An assignment ψ of an s-subset of Fin r to each edge of K_n is a valid set-coloring for parameters (p, q) if on every p-vertex subset P, the union of the sets assigned to the edges induced by P has cardinality at least q.
-/

/-- Predicate that ψ : Sym2 (Fin n) → Finset (Fin r) is a valid (p, q, s)-set coloring of the complete graph K_n. -/
def erdos_gyarfas_is_set_coloring (n p q s r : ℕ) (ψ : Sym2 (Fin n) → Finset (Fin r)) : Prop :=
  (∀ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, (ψ e).card = s) ∧
  (∀ P : Finset (Fin n), P.card = p →
    q ≤ (((⊤ : SimpleGraph (Fin n)).edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ P)).biUnion ψ).card)
