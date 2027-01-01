import AFTD.Prelude

/-!
# embed_c

Topic: quantum   Node: 665c6bb983b8

Provenance: formalization of a published result. Source: arXiv:2612.48981 Lemma 2 proof

Embedding an operator on C^d into C^d ⊗ C^d by tensoring with the identity on the first factor.
-/

/-- Embedding an operator on C into A₁ C by tensoring with the identity on A₁. -/
def embed_c (d : ℕ) (E : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := fun ⟨a₁, c⟩ ⟨a'₁, c'⟩ =>
    (if a₁ = a'₁ then (1 : ℂ) else 0) * E c c'
