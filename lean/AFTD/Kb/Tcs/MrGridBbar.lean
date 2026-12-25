import AFTD.Prelude
import AFTD.Kb.Tcs.MrGridPairPerm
import AFTD.Kb.Tcs.MrGridB

/-!
# mr_grid_bbar

Topic: information   Node: 4e4e65c28c3e

Provenance: helper lemma. step towards op_4443_five_row_mr_grid_char2_baseline_bound

The symmetrized invariant $\bar b(S) := \sum_{\pi \in S_5} b(\pi S)$ over all permutations of the five rows.
-/

/-- Symmetrization of b over the S_5 action on row pairs. -/
noncomputable def mr_grid_bbar (d n : ℕ) (w : Fin 5 → Fin n → Fin d → ZMod 2) (i : Fin n) (c : Fin 5 × Fin 5 → Fin n → Fin 32) (P : Fin 5 × Fin 5 → Finset (Fin n)) (S : Finset (Fin 5 × Fin 5)) : ZMod 32 := ∑ π : Equiv.Perm (Fin 5), mr_grid_b d n w i c P (S.map (mr_grid_pairPerm π).toEmbedding)
