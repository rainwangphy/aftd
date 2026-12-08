import AFTD.Prelude

/-!
# grid_corrector_w_domcoef

Topic: information   Node: 6d5373a26a4d

Provenance: helper lemma. step towards grid_corrector_decoding_prob_bound

The number of coordinates $i$ at which $v_i = x_i$ and $x_i + 1 < k$; this is the binary logarithm of the size of the fibre of $\mathrm{grid\_corrector\_w}(x,\cdot)$ over $v$.
-/

/-- Number of coordinates where v agrees with x and x has room above it; log2 of the fibre size of grid_corrector_w. -/
def grid_corrector_w_domcoef {n k : ℕ} (x v : Fin n → Fin k) : ℕ := (Finset.univ.filter (fun i : Fin n => v i = x i ∧ (x i).val + 1 < k)).card
