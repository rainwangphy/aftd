import AFTD.Prelude

/-!
# matroid_has_coherent_2_coloring

Topic: combinatorics   Node: c4bab7ed24fd

Provenance: formalization of a published result. Source: arXiv:2612.26857 Sec. 2.2

A matroid $M$ admits a coherent 2-coloring with respect to singletons $\{x\}$ and $\{y\}$ if there is a partition of its ground set $E = E_1 \sqcup E_2$ such that both $E_i \setminus \{x\}$ and $E_i \setminus \{y\}$ are independent in $M$ for $i \in \{1, 2\}$.
-/

/-- A matroid M admits a coherent 2-coloring with singleton exceptions {x} and {y} if its ground set partitions into two sets E₁, E₂ such that Eᵢ \ {x} and Eᵢ \ {y} are independent for each i. -/
def matroid_has_coherent_2_coloring {α : Type*} (M : Matroid α) (x y : α) : Prop := ∃ E₁ E₂ : Set α,
    E₁ ∪ E₂ = M.E ∧ Disjoint E₁ E₂ ∧
    M.Indep (E₁ \ {x}) ∧ M.Indep (E₁ \ {y}) ∧
    M.Indep (E₂ \ {x}) ∧ M.Indep (E₂ \ {y})
