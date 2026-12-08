import AFTD.Prelude

/-!
# grid_corrector_y

Topic: information   Node: 53e17f8852a9

Provenance: formalization of a published result. Source: arXiv:2612.07561 Section 2

For implicit parameters $n, k \in \mathbb{N}$, given vectors $x, z : \mathrm{Fin}\,n \to \mathrm{Fin}\,k$, the function \texttt{grid\_corrector\_y} constructs the vector in $\mathrm{Fin}\,n \to \mathrm{Fin}\,k$ whose $i$-th coordinate is $x_i - z_i$ as an element of $\mathrm{Fin}\,k$ if $(z_i : \mathbb{N}) \le (x_i : \mathbb{N})$, and $x_i + k - z_i$ as an element of $\mathrm{Fin}\,k$ otherwise.
-/

/-- Coordinatewise construction of the first query point y for the grid local corrector. -/
def grid_corrector_y {n k : ℕ} (x z : Fin n → Fin k) : Fin n → Fin k :=
  fun i =>
    if h : (z i : ℕ) ≤ (x i : ℕ) then
      ⟨(x i : ℕ) - (z i : ℕ), by omega⟩
    else
      ⟨(x i : ℕ) + k - (z i : ℕ), by have := (x i).isLt; have := (z i).isLt; omega⟩
