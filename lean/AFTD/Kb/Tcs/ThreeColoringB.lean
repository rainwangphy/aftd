import AFTD.Prelude

/-!
# three_coloring_b

Topic: combinatorics   Node: 75bc704fa476

Provenance: formalization of a published result. Source: scout/2612-33642-a-nearly-linear-bound-for-the-intersection-spectrum-of-3-ch.md:174

Given a 3-coloring $c : V \to \{0, 1, 2\}$ of a finite set $V$ and a color $i \in \{0, 1, 2\}$, $three\_coloring\_b(i, c)$ is the subset of vertices $v \in V$ such that $c(v) \ne i$.
-/

/-- The subset of vertices in V whose color under c is different from i. -/
def three_coloring_b {V : Type*} [Fintype V] (i : Fin 3) (c : V → Fin 3) : Finset V := Finset.univ.filter (fun v => c v ≠ i)
