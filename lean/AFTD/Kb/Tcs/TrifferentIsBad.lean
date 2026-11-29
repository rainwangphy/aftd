import AFTD.Prelude

/-!
# trifferent_is_bad

Topic: information   Node: 1109a55d14af

Provenance: formalization of a published result. Source: arXiv:2611.33212, Section 2.1

A triple of ternary words $x, y, z \in (\mathrm{Fin}\,3)^n$ of blocklength $n$ is bad if it has no rainbow coordinate, that is, for every coordinate $i \in \mathrm{Fin}\,n$, the set $\{x_i, y_i, z_i\}$ has cardinality at most $2$.
-/

/-- A triple of ternary words of blocklength n is bad if it has no rainbow coordinate. -/
def trifferent_is_bad {n : ℕ} (x y z : Fin n → Fin 3) : Prop := ∀ i : Fin n, ({x i, y i, z i} : Finset (Fin 3)).card ≤ 2
