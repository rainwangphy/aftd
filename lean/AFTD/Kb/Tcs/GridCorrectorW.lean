import AFTD.Prelude

/-!
# grid_corrector_w

Topic: information   Node: 7e178a6ccb4d

Provenance: formalization of a published result. Source: arXiv:2612.07561 Section 2

Given query vector $x$ and seed vector $z$ in $\{0, \dots, k-1\}^n$, the third query point $w \in \{0, \dots, k-1\}^n$ of the grid local corrector has coordinate $w_i = z_i$ if $z_i \le x_i$ and $w_i = z_i - 1$ otherwise.
-/

/-- Coordinatewise construction of the third query point w for the grid local corrector. -/
def grid_corrector_w {n k : ℕ} (x z : Fin n → Fin k) : Fin n → Fin k :=
  fun i =>
    if h : (z i : ℕ) ≤ (x i : ℕ) then
      z i
    else
      ⟨(z i : ℕ) - 1, by have := (z i).isLt; omega⟩
