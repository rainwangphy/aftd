import AFTD.Prelude

/-!
# mr_grid_cycle_cond

Topic: information   Node: 0cb5f6f5ba43

Provenance: helper lemma. step towards op_4443_five_row_mr_grid_char2_baseline_bound

The characteristic-2 MR grid cycle condition, written in terms of row potentials: for every cycle length $k \ge 2$, every injective tuple of $k$ rows and every injective tuple of $k$ columns, the alternating sum of potential differences $\sum_{i} (\lambda_{r_i,c_i} - \lambda_{r_{i+1},c_i})$ is nonzero in $\mathbb{F}_2^d$.
-/

/-- MR grid cycle condition in potential form, over F_2^d (d coordinates, values in ZMod 2). -/
def mr_grid_cycle_cond (d n : ℕ) (w : Fin 5 → Fin n → Fin d → ZMod 2) : Prop := ∀ (k : ℕ) (hk : 2 ≤ k) (r : Fin k → Fin 5) (_hr : Function.Injective r) (c : Fin k → Fin n) (_hc : Function.Injective c), haveI : NeZero k := ⟨by omega⟩; (∑ i : Fin k, (w (r i) (c i) - w (r (i + 1)) (c i))) ≠ 0
