import AFTD.Prelude

/-!
# op3583_linear_derivative

Topic: combinatorics   Node: f7c58026205a

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

There exists a linear operator on real functions of a real variable returning the derivative at every point of differentiability.
-/

open Finset Filter Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem op3583_linear_derivative :
    ∃ D : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ),
      ∀ (f : ℝ → ℝ) (x y : ℝ), HasDerivAt f y x → D f x = y := by
  have aux (x : ℝ) : ∃ T : (ℝ → ℝ) →ₗ[ℝ] ℝ,
      ∀ (f : ℝ → ℝ) (y : ℝ), HasDerivAt f y x → T f = y := by
    let S : Submodule ℝ (ℝ → ℝ) :=
      { carrier := {f | DifferentiableAt ℝ f x}
        zero_mem' := differentiableAt_const _
        add_mem' := fun {_ _} hf hg => DifferentiableAt.add hf hg
        smul_mem' := fun c _ hf => DifferentiableAt.const_smul hf c }
    let T : S →ₗ[ℝ] ℝ :=
      { toFun := fun f => deriv (f : ℝ → ℝ) x
        map_add' := fun f g => ((DifferentiableAt.hasDerivAt f.property).add
          (DifferentiableAt.hasDerivAt g.property)).deriv
        map_smul' := fun c f => ((DifferentiableAt.hasDerivAt f.property).const_smul c).deriv }
    obtain ⟨U,hU⟩ := T.exists_extend
    refine ⟨U,fun f y h => ?_⟩
    let u : S := ⟨f,h.differentiableAt⟩
    exact (LinearMap.congr_fun hU u).trans h.deriv
  choose T ht using aux
  exact ⟨LinearMap.pi T,fun f x y h => ht x f y h⟩
