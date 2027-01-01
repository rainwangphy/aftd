import AFTD.Prelude

/-!
# embed_input

Topic: quantum   Node: 034e3b7ab95c

Provenance: formalization of a published result. Source: arXiv:2612.48981, Lemma 2 proof

For a dimension d and a complex matrix E of size d × d indexed by Fin d, embed_input E is the matrix indexed by Fin d × Fin d whose entry at (a1, c) and (a1', c') is E c c' if a1 = a1' and 0 otherwise, representing I_d ⊗ E.
-/

/-- Embeds a d × d complex matrix E on register C into Fin d × Fin d as I_d ⊗ E. -/
def embed_input {d : ℕ} (E : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := fun ⟨a1, c⟩ ⟨a1', c'⟩ => if a1 = a1' then E c c' else 0
