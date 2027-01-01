import AFTD.Prelude

/-!
# path_rainbow_density

Topic: combinatorics   Node: bd4931f46db5

Provenance: formalization of a published result. Source: arXiv:2612.51107 Section 0, equation (I.1)

The rainbow density of the path P_{m+1} on m+1 vertices with m edges in a q-colour probability graphon W is the sum over all injective colourings of the integral of the product of edge weights over vertex positions in [0,1]^{m+1}.
-/

/-- Rainbow density of the path P_{m+1} with m edges in a q-colour probability graphon W. -/
noncomputable def path_rainbow_density (m q : ℕ) (W : Fin q → ℝ → ℝ → ℝ) : ℝ :=
  ∑ σ : {f : Fin m → Fin q // Function.Injective f},
    ∫ x in Set.pi Set.univ (fun _ : Fin (m + 1) => Set.Icc (0 : ℝ) 1),
      ∏ i : Fin m, W (σ.val i) (x i.castSucc) (x i.succ)
