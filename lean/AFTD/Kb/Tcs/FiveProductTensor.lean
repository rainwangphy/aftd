import AFTD.Prelude
import AFTD.Kb.Tcs.FiveProductTensorTerm

/-!
# five_product_tensor

Topic: algebraic_complexity   Node: 295f1a5fd83b

Provenance: formalization of a published result. Source: arXiv:2612.07975 equations (2) and (4) -- Optimal Bilinear Complexity for Thin Rectangular Matrix Multiplication

Given a commutative ring $R$, a natural number $M$, an element $x \in R$, and functions $A : (\text{Fin } M \to \text{Fin } 2) \to (\text{Fin } M \to \text{Fin } 3) \to R$, $B : (\text{Fin } M \to \text{Fin } 3) \to (\text{Fin } M \to \text{Fin } 2) \to R$, and $C : (\text{Fin } M \to \text{Fin } 2) \to (\text{Fin } M \to \text{Fin } 2) \to R$, `five_product_tensor x A B C` is the sum over all $\sigma : \text{Fin } M \to \text{Fin } 5$ of `five_product_tensor_term x σ A B C`.
-/

/-- The M-th tensor power of the five-product identity, summing all 5^M rank-one terms. -/
def five_product_tensor {R : Type*} [CommRing R] {M : ℕ} (x : R)
    (A : (Fin M → Fin 2) → (Fin M → Fin 3) → R)
    (B : (Fin M → Fin 3) → (Fin M → Fin 2) → R)
    (C : (Fin M → Fin 2) → (Fin M → Fin 2) → R) : R :=
  ∑ σ : Fin M → Fin 5, five_product_tensor_term x σ A B C
