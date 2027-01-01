import AFTD.Prelude
import AFTD.Kb.Tcs.IsCliqueSaturated

/-!
# sat_clique_3

Topic: graphs   Node: 8e765c052ac3

Provenance: formalization of a published result. Source: arXiv:2612.42908 after Theorem 1.3

The third smallest number of r-cliques in an n-vertex K_s-saturated graph, denoted sat_3(n, K_r, K_s) (or 0 if fewer than three distinct values exist).
-/

open scoped Classical in
/-- The third smallest number of r-cliques in an n-vertex K_s-saturated graph, denoted sat_3(n, K_r, K_s). -/
noncomputable def sat_clique_3 (n r s : ℕ) : ℕ :=
  (((Finset.filter (fun G : SimpleGraph (Fin n) => is_clique_saturated G s) Finset.univ).image
    (fun G => (G.cliqueFinset r).card)).sort (· ≤ ·)).getD 2 0
