import AFTD.Prelude
import AFTD.Kb.Tcs.FiveProductU
import AFTD.Kb.Tcs.FiveProductV
import AFTD.Kb.Tcs.FiveProductW

/-!
# five_product_tensor_term

Topic: algebraic_complexity   Node: 20bc32dcc623

Provenance: formalization of a published result. Source: arXiv:2612.07975 equations (2) and (4) -- Optimal Bilinear Complexity for Thin Rectangular Matrix Multiplication

Given a commutative ring $R$, a natural number $M$, an element $x \in R$, a sequence $\sigma : \text{Fin } M \to \text{Fin } 5$, and functions $A : (\text{Fin } M \to \text{Fin } 2) \to (\text{Fin } M \to \text{Fin } 3) \to R$, $B : (\text{Fin } M \to \text{Fin } 3) \to (\text{Fin } M \to \text{Fin } 2) \to R$, and $C : (\text{Fin } M \to \text{Fin } 2) \to (\text{Fin } M \to \text{Fin } 2) \to R$, `five_product_tensor_term x σ A B C` is the product of $(\sum_{i, j} (\prod_{s : \text{Fin } M} \text{five\_product\_u } x\ (\sigma\ s)\ (i\ s)\ (j\ s)) * A(i, j))$, $(\sum_{j, k} (\prod_{s : \text{Fin } M} \text{five\_product\_v } x\ (\sigma\ s)\ (j\ s)\ (k\ s)) * B(j, k))$, and $(\sum_{k, i} (\prod_{s : \text{Fin } M} \text{five\_product\_w } x\ (\sigma\ s)\ (k\ s)\ (i\ s)) * C(k, i))$.
-/

/-- The rank-one term in the M-th tensor power of the five-product identity indexed by a sequence of 5 choices. -/
def five_product_tensor_term {R : Type*} [CommRing R] {M : ℕ} (x : R) (σ : Fin M → Fin 5)
    (A : (Fin M → Fin 2) → (Fin M → Fin 3) → R)
    (B : (Fin M → Fin 3) → (Fin M → Fin 2) → R)
    (C : (Fin M → Fin 2) → (Fin M → Fin 2) → R) : R :=
  (∑ i, ∑ j, (∏ s : Fin M, five_product_u x (σ s) (i s) (j s)) * A i j) *
  (∑ j, ∑ k, (∏ s : Fin M, five_product_v x (σ s) (j s) (k s)) * B j k) *
  (∑ k, ∑ i, (∏ s : Fin M, five_product_w x (σ s) (k s) (i s)) * C k i)
