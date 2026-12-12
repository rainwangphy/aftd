import AFTD.Prelude

/-!
# partial_transpose_bipartite

Topic: quantum   Node: 1a4b6d24452c

Provenance: helper lemma. step towards op_2452_one_qubit

The partial transpose of a bipartite matrix over a product index type α × β, transposing the second factor only: entry (i₁,j₁),(i₂,j₂) is ρ (i₁,j₂) (i₂,j₁).
-/

/-- Partial transpose of a bipartite matrix: transpose the second factor only. -/
def partial_transpose_bipartite {α β : Type*} (ρ : Matrix (α × β) (α × β) ℂ) :
    Matrix (α × β) (α × β) ℂ := Matrix.of fun (i₁, j₁) (i₂, j₂) => ρ (i₁, j₂) (i₂, j₁)
