import AFTD.Prelude

/-!
# integer_lattice_graph

Topic: graphs   Node: ab57ea09a738

Provenance: formalization of a published result. Source: arXiv:2612.19418 Section 1

The integer lattice graph $\mathbb{Z}^m$ has vertex set $\mathrm{Fin}\, m \to \mathbb{Z}$, with edges between vertices that differ by $\pm 1$ in exactly one coordinate and agree in all other coordinates.
-/

/-- The integer lattice graph on ℤ^m with unit-step adjacency. -/
def integer_lattice_graph (m : ℕ) : SimpleGraph (Fin m → ℤ) := {
  Adj := fun x y => ∃ i : Fin m, (x i - y i = 1 ∨ x i - y i = -1) ∧ ∀ j ≠ i, x j = y j
  symm := ⟨by
    intro x y ⟨i, h, hj⟩
    refine ⟨i, ?_, fun j hjne => (hj j hjne).symm⟩
    rcases h with h | h <;> omega⟩
  loopless := ⟨by
    intro x ⟨i, h, _⟩
    rcases h with h | h <;> omega⟩
}
