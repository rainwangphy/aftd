import AFTD.Prelude
import AFTD.Kb.Tcs.HammingWeightCol

/-!
# restrict_matrix_c

Topic: algebraic_complexity   Node: fe6f7985cc89

Provenance: formalization of a published result. Source: arXiv:2612.07975 Lemma 5.1 -- Optimal Bilinear Complexity for Thin Rectangular Matrix Multiplication

The restriction of tensor $C$ under $\mathcal{R}_{m,w}$, which sets $C(k, i)$ to $0$ whenever the Hamming weight of $k$ is not $w$.
-/

/-- Hamming weight restriction on input C setting entries with column weight not equal to w to zero. -/
def restrict_matrix_c {R : Type*} [Zero R] {M : ℕ} (w : ℕ)
    (C : (Fin M → Fin 2) → (Fin M → Fin 2) → R) :
    (Fin M → Fin 2) → (Fin M → Fin 2) → R :=
  fun k i => if hamming_weight_col k = w then C k i else 0
