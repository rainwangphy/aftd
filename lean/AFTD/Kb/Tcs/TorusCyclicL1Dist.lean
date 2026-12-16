import AFTD.Prelude

/-!
# torus_cyclic_l1_dist

Topic: combinatorics   Node: 68e563b2902b

Provenance: formalization of a published result. Source: arXiv:2612.20038, Corollary 1.2

The cyclic $\ell_1$ distance between two points $x$ and $y$ on the $d$-dimensional flat torus $(\mathbb{R}/\mathbb{Z})^d$, defined as the sum over $j \in \{0, \dots, d-1\}$ of the circle distances $\operatorname{dist}(x_j, y_j)$ on $\mathbb{R}/\mathbb{Z}$.
-/

/-- The cyclic l1 metric on the d-dimensional flat torus represented by Fin d → AddCircle (1 : ℝ). -/
noncomputable def torus_cyclic_l1_dist (d : ℕ) (x y : Fin d → AddCircle (1 : ℝ)) : ℝ := ∑ j : Fin d, dist (x j) (y j)
