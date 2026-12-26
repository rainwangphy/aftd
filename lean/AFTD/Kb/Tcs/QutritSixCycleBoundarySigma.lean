import AFTD.Prelude

/-!
# qutrit_six_cycle_boundary_sigma

Topic: quantum   Node: 2d3091bc253e

Provenance: helper lemma. step towards qutrit_convolution_ppt_bosonic_extension_hierarchy_never_exact

The separable diagonal six-cycle boundary environment σ₀ = diag(1/2, 1/2, 0).
-/

/-- The diagonal six-cycle boundary environment diag(1/2,1/2,0) used to localize the k ≥ 3 search. -/
noncomputable def qutrit_six_cycle_boundary_sigma : Matrix (Fin 3) (Fin 3) ℂ := !![(1 / 2 : ℂ), 0, 0; 0, (1 / 2 : ℂ), 0; 0, 0, 0]
