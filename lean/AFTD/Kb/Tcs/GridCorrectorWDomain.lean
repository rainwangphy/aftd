import AFTD.Prelude

/-!
# grid_corrector_w_domain

Topic: information   Node: 42ed57008298

Provenance: helper lemma. step towards grid_corrector_decoding_prob_bound

The "interior" domain of the grid corrector's third query point at query $x$: the set of $v : (\mathrm{Fin}\,n \to \mathrm{Fin}\,k)$ such that for every coordinate $i$ either $v_i \le x_i$ or $v_i + 1 < k$.
-/

/-- Interior domain of grid_corrector_w at query x: coordinates are either below x or have a successor. -/
def grid_corrector_w_domain {n k : ℕ} (x : Fin n → Fin k) : Finset (Fin n → Fin k) := Finset.univ.filter (fun v => ∀ i, (v i).val ≤ (x i).val ∨ (v i).val + 1 < k)
