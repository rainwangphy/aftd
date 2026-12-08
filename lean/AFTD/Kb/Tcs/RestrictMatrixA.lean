import AFTD.Prelude
import AFTD.Kb.Tcs.HammingWeightInner

/-!
# restrict_matrix_a

Topic: algebraic_complexity   Node: 7d65416194da

Provenance: formalization of a published result. Source: arXiv:2612.07975 Lemma 5.1 -- Optimal Bilinear Complexity for Thin Rectangular Matrix Multiplication

Given a type $R$ with a zero element, a natural number $M$, a natural number $m$, and an array $A : (\text{Fin } M \to \text{Fin } 2) \to (\text{Fin } M \to \text{Fin } 3) \to R$, `restrict_matrix_a m A` is the array of type $(\text{Fin } M \to \text{Fin } 2) \to (\text{Fin } M \to \text{Fin } 3) \to R$ whose $(i, j)$ entry is $A(i, j)$ if `hamming_weight_inner j = m`, and $0$ otherwise.
-/

/-- Hamming weight restriction on input A setting entries with inner weight not equal to m to zero. -/
def restrict_matrix_a {R : Type*} [Zero R] {M : ℕ} (m : ℕ)
    (A : (Fin M → Fin 2) → (Fin M → Fin 3) → R) :
    (Fin M → Fin 2) → (Fin M → Fin 3) → R :=
  fun i j => if hamming_weight_inner j = m then A i j else 0
