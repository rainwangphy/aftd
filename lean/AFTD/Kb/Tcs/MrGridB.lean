import AFTD.Prelude
import AFTD.Kb.Tcs.MrGridAlg
import AFTD.Kb.Tcs.MrGridTau
import AFTD.Kb.Tcs.MrGridW

/-!
# mr_grid_b

Topic: information   Node: aaaaf683cc01

Provenance: helper lemma. step towards op_4443_five_row_mr_grid_char2_baseline_bound

For an edge set $S$, the element $b(S) := \tau\bigl(\prod_{e\in S}(W_e - 1)\bigr) \in \mathbb{Z}/32\mathbb{Z}$, the coefficient of the identity in the product of the shifted $W_e$'s.
-/

/-- tau of the product of (W_e - 1) over an edge set. -/
noncomputable def mr_grid_b (d n : ℕ) (w : Fin 5 → Fin n → Fin d → ZMod 2) (i : Fin n) (c : Fin 5 × Fin 5 → Fin n → Fin 32) (P : Fin 5 × Fin 5 → Finset (Fin n)) (S : Finset (Fin 5 × Fin 5)) : ZMod 32 := mr_grid_tau d (∏ e ∈ S, (mr_grid_W d n w i c P e - 1))
