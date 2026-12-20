import AFTD.Prelude
import AFTD.Kb.Tcs.IsHadamardMatrix

/-!
# HasHadamardPairing

Topic: combinatorics   Node: 0766bad6a975

Provenance: formalization of a published result. Source: arXiv:2612.25699 Sec. 1 and Sec. 7

A $(2k) \times (2k)$ integer matrix $H$ has a Hadamard pairing into $2 \times 2$ blocks if there exist bijections $e_r, e_c : \mathrm{Fin}\,k \times \mathrm{Fin}\,2 \simeq \mathrm{Fin}\,(2k)$ such that for all $i, j \in \mathrm{Fin}\,k$, the $2 \times 2$ submatrix $(a, b) \mapsto H(e_r(i, a), e_c(j, b))$ is a Hadamard matrix.
-/

/-- A real matrix of order 2k has a Hadamard pairing if its rows and columns can be partitioned into k pairs such that every 2x2 submatrix is a Hadamard matrix. -/
def HasHadamardPairing (k : ℕ) (H : Matrix (Fin (2 * k)) (Fin (2 * k)) ℤ) : Prop := ∃ (er : Fin k × Fin 2 ≃ Fin (2 * k)) (ec : Fin k × Fin 2 ≃ Fin (2 * k)),
    ∀ (i j : Fin k),
      IsHadamardMatrix (fun a b => H (er (i, a)) (ec (j, b)))
