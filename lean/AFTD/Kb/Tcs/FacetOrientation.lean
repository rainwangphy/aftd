import AFTD.Prelude

/-!
# facet_orientation

Topic: combinatorics   Node: f03d2d89c9fe

Provenance: formalization of a published result. Source: arXiv:2612.31706 Section 2

The restriction of an out-map $\Psi$ on the $(n+1)$-dimensional hypercube to the facet perpendicular to coordinate $i$ with value $a \in \mathrm{Bool}$ is the out-map on the $n$-dimensional hypercube sending $w$ and $j$ to $\Psi(\mathrm{Fin.insertNth}\ i\ a\ w)(\mathrm{Fin.succAbove}\ i\ j)$.
-/

/-- Restriction of an out-map to a facet along dimension i with fixed value a. -/
def facet_orientation (n : ℕ) (Ψ : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool)) (i : Fin (n + 1)) (a : Bool) : (Fin n → Bool) → (Fin n → Bool) := fun w j => Ψ (i.insertNth a w) (i.succAbove j)
