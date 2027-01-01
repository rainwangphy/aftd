import AFTD.Prelude
import AFTD.Kb.Tcs.IsCliqueSaturated

/-!
# sat_clique

Topic: graphs   Node: 00792d4e5c99

Provenance: formalization of a published result. Source: arXiv:2612.42908, Section 1

The generalized saturation number sat(n, K_r, K_s) is the minimum number of r-cliques in an n-vertex K_s-saturated graph (or 0 if no such graph exists).
-/

open scoped Classical in
/-- The generalized saturation number sat(n, K_r, K_s): the minimum number of r-cliques in an n-vertex K_s-saturated graph. -/
noncomputable def sat_clique (n r s : ℕ) : ℕ :=
  (((Finset.filter (fun G : SimpleGraph (Fin n) => is_clique_saturated G s) Finset.univ).image
    (fun G => (G.cliqueFinset r).card)).sort (· ≤ ·)).getD 0 0
