import AFTD.Prelude

/-!
# grid_corrector_w_section

Topic: information   Node: 71ebd5c2ed9d

Provenance: helper lemma. step towards grid_corrector_decoding_prob_bound

A canonical preimage for $\mathrm{grid\_corrector\_w}(x,\cdot)$: coordinate $i$ is $v_i$ if $v_i \le x_i$, and $v_i+1$ if $v_i > x_i$ and $v_i+1<k$, and $v_i$ otherwise.
-/

/-- Canonical right-inverse candidate for grid_corrector_w at query x. -/
def grid_corrector_w_section {n k : ℕ} (x : Fin n → Fin k) (v : Fin n → Fin k) : Fin n → Fin k := fun i => if h : (v i).val ≤ (x i).val then v i
    else if h2 : (v i).val + 1 < k then ⟨(v i).val + 1, h2⟩ else v i
