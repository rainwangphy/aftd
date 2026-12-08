import AFTD.Prelude
import AFTD.Kb.Tcs.HammingWeightInner
import AFTD.Kb.Tcs.HammingWeightCol

/-!
# restrict_matrix_b

Topic: algebraic_complexity   Node: 5e37f4ee78ca

Provenance: formalization of a published result. Source: arXiv:2612.07975 Lemma 5.1 -- Optimal Bilinear Complexity for Thin Rectangular Matrix Multiplication

The restriction of tensor $B$ under $\mathcal{R}_{m,w}$, which sets $B(j, k)$ to $0$ whenever the Hamming weight of $j$ is not $m$ or the Hamming weight of $k$ is not $w$.
-/

/-- Hamming weight restriction on input B setting entries with inner weight not m or column weight not w to zero. -/
def restrict_matrix_b {R : Type*} [Zero R] {M : ℕ} (m w : ℕ)
    (B : (Fin M → Fin 3) → (Fin M → Fin 2) → R) :
    (Fin M → Fin 3) → (Fin M → Fin 2) → R :=
  fun j k => if hamming_weight_inner j = m ∧ hamming_weight_col k = w then B j k else 0
