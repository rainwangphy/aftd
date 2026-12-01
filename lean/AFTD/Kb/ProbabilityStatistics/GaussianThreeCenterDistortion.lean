import AFTD.Prelude

/-!
# gaussian_three_center_distortion

Topic: estimation   Node: 45ab1248a892

Provenance: formalization of a published result. Source: arXiv:2611.36858

Given a real number $t$, a proof $ht : 0 < t$, and a finite set (Finset) $C$ of points in $\mathbb{R} \times \mathbb{R}$, this is the Bochner integral over $x = (x_1, x_2) \in \mathbb{R} \times \mathbb{R}$ with respect to the product measure `(gaussianReal 0 1).prod (gaussianReal 0 ⟨t, ht.le⟩)` of the function mapping $x$ to: if $C$ is nonempty, the minimum over $c \in C$ of $(x_1 - c_1)^2 + (x_2 - c_2)^2$, and 0 otherwise.
-/

/-- Mean squared quantization error of a finite codebook in ℝ × ℝ for bivariate Gaussian with marginal variances 1 and t. -/
noncomputable def gaussian_three_center_distortion (t : ℝ) (ht : 0 < t) (C : Finset (ℝ × ℝ)) : ℝ := ∫ x, (if h : C.Nonempty then C.inf' h (fun c => (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2) else 0) ∂((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 ⟨t, ht.le⟩))
