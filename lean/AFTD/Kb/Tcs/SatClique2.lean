import AFTD.Prelude
import AFTD.Kb.Tcs.IsCliqueSaturated

/-!
# sat_clique_2

Topic: graphs   Node: 30ad0a7603e8

Provenance: formalization of a published result. Source: arXiv:2612.42908, Section 1

The second smallest number of r-cliques in an n-vertex K_s-saturated graph, denoted sat_2(n, K_r, K_s) (or 0 if fewer than two distinct values exist).
-/

open scoped Classical in
/-- The second smallest number of r-cliques in an n-vertex K_s-saturated graph, denoted sat_2(n, K_r, K_s). -/
noncomputable def sat_clique_2 (n r s : ℕ) : ℕ :=
  (((Finset.filter (fun G : SimpleGraph (Fin n) => is_clique_saturated G s) Finset.univ).image
    (fun G => (G.cliqueFinset r).card)).sort (· ≤ ·)).getD 1 0
