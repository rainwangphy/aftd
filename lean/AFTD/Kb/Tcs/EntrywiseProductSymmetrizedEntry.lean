import AFTD.Prelude

/-!
# entrywise_product_symmetrized_entry

Topic: combinatorics   Node: 4750b9aaa462

Provenance: helper lemma. folklore

For any type $n$, any square real matrices $X, U, V$ indexed by $n \times n$, and any indices $i, j \in n$, the $(i, j)$-th entry of $X \odot X \odot V + 2 \cdot (X \odot U \odot U^\top)$ is equal to $(X_{ij})^2 V_{ij} + 2 X_{ij} U_{ij} U_{ji}$, where $\odot$ is the Hadamard product and $U^\top$ is the transpose of $U$.
-/

open Matrix in
/-- The (i, j) entry of the symmetrized entrywise matrix product X ⊙ X ⊙ V + 2 • (X ⊙ U ⊙ Uᵀ) equals X_{ij}² V_{ij} + 2 X_{ij} U_{ij} U_{ji}. -/
lemma entrywise_product_symmetrized_entry {n : Type*} (X U V : Matrix n n ℝ) (i j : n) :
    (X ⊙ X ⊙ V + (2 : ℝ) • (X ⊙ U ⊙ Uᵀ)) i j =
      (X i j) ^ 2 * V i j + 2 * X i j * U i j * U j i := by
  simp [Matrix.transpose_apply, pow_two]
  ring
