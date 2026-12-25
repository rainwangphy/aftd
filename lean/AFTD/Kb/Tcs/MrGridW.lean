import AFTD.Prelude
import AFTD.Kb.Tcs.MrGridAlg

/-!
# mr_grid_W

Topic: information   Node: 3e5672e60b5b

Provenance: helper lemma. step towards op_4443_five_row_mr_grid_char2_baseline_bound

For an ordered row pair $e=(a,b)$, a distinguished column $i$, coefficients $c$ and spanning sets $P$, the group-algebra element $W_e := \sum_{j \in P_e} c_{e,j} [\,(\lambda_{a,j}-\lambda_{b,j}) - (\lambda_{a,i}-\lambda_{b,i})\,] \in R[G]$.
-/

/-- The group-algebra element W_e encoding [u_e(j) - u_e(i)] combinations. -/
noncomputable def mr_grid_W (d n : ℕ) (w : Fin 5 → Fin n → Fin d → ZMod 2) (i : Fin n) (c : Fin 5 × Fin 5 → Fin n → ZMod 32) (P : Fin 5 × Fin 5 → Finset (Fin n)) (e : Fin 5 × Fin 5) : mr_grid_alg d := ∑ j ∈ P e, c e j • MonoidAlgebra.single (Multiplicative.ofAdd ((w e.1 j - w e.2 j) - (w e.1 i - w e.2 i))) (1 : ZMod 32)
