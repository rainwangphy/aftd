import AFTD.Prelude

/-!
# five_product_v

Topic: algebraic_complexity   Node: 323aa1ccf8d1

Provenance: formalization of a published result. Source: arXiv:2612.07975 equation (2) -- Optimal Bilinear Complexity for Thin Rectangular Matrix Multiplication

Given a commutative ring $R$, an element $x \in R$, and indices $s \in \text{Fin } 5$, $j \in \text{Fin } 3$, and $k \in \text{Fin } 2$, `five_product_v x s j k` is the element of $R$ defined by matching on $(s.val, j.val, k.val)$: $1$ on $(0, 1, 0)$, $(1, 2, 0)$, $(2, 1, 0)$, $(3, 2, 0)$, $(4, 1, 0)$, and $(4, 2, 0)$; $x^2$ on $(0, 0, 0)$; $-x$ on $(2, 0, 1)$; $x$ on $(3, 0, 1)$; and $0$ otherwise.
-/

/-- The matrix coefficients for the B-linear form in summand s of the five-product identity. -/
def five_product_v {R : Type*} [CommRing R] (x : R) (s : Fin 5) (j : Fin 3) (k : Fin 2) : R :=
  match s.val, j.val, k.val with
  | 0, 1, 0 => 1
  | 0, 0, 0 => x ^ 2
  | 1, 2, 0 => 1
  | 2, 1, 0 => 1
  | 2, 0, 1 => -x
  | 3, 2, 0 => 1
  | 3, 0, 1 => x
  | 4, 1, 0 => 1
  | 4, 2, 0 => 1
  | _, _, _ => 0
