import AFTD.Prelude
import AFTD.Kb.Tcs.ErdosGyarfasIsSetColoring

/-!
# erdos_gyarfas_has_set_coloring

Topic: combinatorics   Node: 523467aa4159

Provenance: formalization of a published result. Source: arXiv:2612.01688, Definition 1

There exists an assignment of s-subsets of Fin r to the edges of K_n such that every p-vertex subset spans at least q distinct colors in union.
-/

/-- Existence of a valid (p, q, s)-set coloring of K_n using r colors. -/
def erdos_gyarfas_has_set_coloring (n p q s r : ℕ) : Prop :=
  ∃ ψ : Sym2 (Fin n) → Finset (Fin r), erdos_gyarfas_is_set_coloring n p q s r ψ
