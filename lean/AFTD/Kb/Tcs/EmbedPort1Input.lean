import AFTD.Prelude

/-!
# embed_port1_input

Topic: quantum   Node: 0716a1bde6fd

Provenance: formalization of a published result. Source: arXiv:2612.48981, Lemma 2 proof

For a dimension d and a complex matrix M indexed by Fin d × Fin d, embed_port1_input M is the matrix indexed by Fin d × Fin d × Fin d whose entry at (a1, a2, c) and (a1', a2', c') is M (a1, c) (a1', c') if a2 = a2' and 0 otherwise, representing M ⊗ I_d.
-/

/-- Embeds a complex matrix M on Fin d × Fin d into Fin d × Fin d × Fin d as M ⊗ I_d on A_1 A_2 C. -/
def embed_port1_input {d : ℕ} (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ := fun ⟨a1, a2, c⟩ ⟨a1', a2', c'⟩ => if a2 = a2' then M ⟨a1, c⟩ ⟨a1', c'⟩ else 0
