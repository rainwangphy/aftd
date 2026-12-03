import AFTD.Prelude
import AFTD.Kb.Tcs.ErdosGyarfasHasSetColoring

/-!
# erdos_gyarfas_set

Topic: combinatorics   Node: f0e99610e407

Provenance: formalization of a published result. Source: arXiv:2612.01688, Definition 1

The set-coloring Erdős–Gyárfás function f_s(n, p, q) is the minimum integer r ≥ s such that there exists an assignment of an s-subset of Fin r to each edge of K_n where the union of edge colors on every p-vertex subset has size at least q.
-/

/-- The set-coloring Erdős–Gyárfás function f_s(n, p, q), defined as the minimum r ≥ s admitting a valid (p, q, s)-set coloring of K_n. -/
noncomputable def erdos_gyarfas_set (n p q s : ℕ) : ℕ :=
  sInf { r : ℕ | s ≤ r ∧ erdos_gyarfas_has_set_coloring n p q s r }
