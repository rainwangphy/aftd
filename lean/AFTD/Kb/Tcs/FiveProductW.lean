import AFTD.Prelude

/-!
# five_product_w

Topic: algebraic_complexity   Node: 2db8d0289320

Provenance: formalization of a published result. Source: arXiv:2612.07975 equation (2) -- Optimal Bilinear Complexity for Thin Rectangular Matrix Multiplication

Given a commutative ring $R$, an element $x \in R$, and indices $s \in \text{Fin } 5$, $k \in \text{Fin } 2$, and $i \in \text{Fin } 2$, `five_product_w x s k i` is the element of $R$ defined by pattern matching on $(s.val, k.val, i.val)$: $1$ if $(s.val, k.val, i.val) \in \{(0, 0, 0), (1, 0, 0), (2, 0, 1), (3, 0, 1), (4, 0, 0), (4, 0, 1)\}$; $-x$ if $(s.val, k.val, i.val) = (1, 1, 0)$; $x$ if $(s.val, k.val, i.val) = (3, 1, 0)$; and $0$ otherwise.
-/

/-- The matrix coefficients for the C-linear form in summand s of the five-product identity. -/
def five_product_w {R : Type*} [CommRing R] (x : R) (s : Fin 5) (k : Fin 2) (i : Fin 2) : R :=
  match s.val, k.val, i.val with
  | 0, 0, 0 => 1
  | 1, 0, 0 => 1
  | 1, 1, 0 => -x
  | 2, 0, 1 => 1
  | 3, 0, 1 => 1
  | 3, 1, 0 => x
  | 4, 0, 0 => 1
  | 4, 0, 1 => 1
  | _, _, _ => 0
