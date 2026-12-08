import AFTD.Prelude
import AFTD.Kb.Tcs.BaseTrilinearAllowed

/-!
# base_trilinear_tensor

Topic: algebraic_complexity   Node: 9769b580cfa8

Provenance: formalization of a published result. Source: arXiv:2612.07975 equations (1) and (4) -- Optimal Bilinear Complexity for Thin Rectangular Matrix Multiplication

Given a commutative ring $R$, a natural number $M$, and functions $A : (\text{Fin } M \to \text{Fin } 2) \to (\text{Fin } M \to \text{Fin } 3) \to R$, $B : (\text{Fin } M \to \text{Fin } 3) \to (\text{Fin } M \to \text{Fin } 2) \to R$, and $C : (\text{Fin } M \to \text{Fin } 2) \to (\text{Fin } M \to \text{Fin } 2) \to R$, `base_trilinear_tensor A B C` is the element of $R$ given by the sum over all $i : \text{Fin } M \to \text{Fin } 2$, $j : \text{Fin } M \to \text{Fin } 3$, and $k : \text{Fin } M \to \text{Fin } 2$ of $A(i, j) * B(j, k) * C(k, i)$ if for all $s : \text{Fin } M$, `base_trilinear_allowed (i s) (j s) (k s) = true`, and $0$ otherwise.
-/

/-- The M-th tensor power of the base trilinear form evaluated on inputs A, B, C. -/
def base_trilinear_tensor {R : Type*} [CommRing R] {M : ℕ}
    (A : (Fin M → Fin 2) → (Fin M → Fin 3) → R)
    (B : (Fin M → Fin 3) → (Fin M → Fin 2) → R)
    (C : (Fin M → Fin 2) → (Fin M → Fin 2) → R) : R :=
  ∑ i : Fin M → Fin 2, ∑ j : Fin M → Fin 3, ∑ k : Fin M → Fin 2,
    if ∀ s : Fin M, base_trilinear_allowed (i s) (j s) (k s) = true then
      A i j * B j k * C k i
    else 0
