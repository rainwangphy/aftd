import AFTD.Prelude

/-!
# five_product_u

Topic: algebraic_complexity   Node: acd53594d2e8

Provenance: formalization of a published result. Source: arXiv:2612.07975 equation (2) -- Optimal Bilinear Complexity for Thin Rectangular Matrix Multiplication

Given a commutative ring $R$, an element $x \in R$, and indices $s \in \text{Fin } 5$, $i \in \text{Fin } 2$, and $j \in \text{Fin } 3$, `five_product_u x s i j` is the element of $R$ defined by matching on $(s.val, i.val, j.val)$: $1$ if $(s.val, i.val, j.val) \in \{(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0)\}$; $x^2$ if $(s.val, i.val, j.val) \in \{(0, 0, 1), (1, 0, 2), (2, 1, 1), (3, 1, 2)\}$; $-1$ if $(s.val, i.val, j.val) = (4, 0, 0)$; and $0$ otherwise.
-/

/-- The matrix coefficients for the A-linear form in summand s of the five-product identity. -/
def five_product_u {R : Type*} [CommRing R] (x : R) (s : Fin 5) (i : Fin 2) (j : Fin 3) : R :=
  match s.val, i.val, j.val with
  | 0, 0, 0 => 1
  | 0, 0, 1 => x ^ 2
  | 1, 0, 0 => 1
  | 1, 0, 2 => x ^ 2
  | 2, 0, 0 => 1
  | 2, 1, 1 => x ^ 2
  | 3, 0, 0 => 1
  | 3, 1, 2 => x ^ 2
  | 4, 0, 0 => -1
  | _, _, _ => 0
