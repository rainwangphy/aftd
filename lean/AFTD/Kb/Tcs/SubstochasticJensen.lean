import AFTD.Prelude

/-!
# substochastic_jensen

Topic: algorithms   Node: f4337ea34a40

Provenance: formalization of a published result. Source: arXiv:2612.36280, Claim 3

Sub-stochastic Jensen's inequality: let f : ℝ → ℝ be a convex function with f 0 ≤ 0, and let w be nonnegative weights summing to at most 1. Then f (∑ i, w i * x i) ≤ ∑ i, w i * f (x i) for any real vector x.
-/

/-- Sub-stochastic Jensen's inequality: convex functions vanishing at zero satisfy Jensen under sub-probability weights. -/
theorem substochastic_jensen {ι : Type*} [Fintype ι] (f : ℝ → ℝ) (hf_cvx : ConvexOn ℝ Set.univ f) (hf_zero : f 0 ≤ 0)
    (w : ι → ℝ) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i ≤ 1) (x : ι → ℝ) :
    f (∑ i, w i * x i) ≤ ∑ i, w i * f (x i) := by
  let w' : Option ι → ℝ := fun o => o.elim (1 - ∑ i, w i) w
  let x' : Option ι → ℝ := fun o => o.elim 0 x
  have hw'_nonneg : ∀ o : Option ι, 0 ≤ w' o := by
    intro o
    cases o with
    | none => exact sub_nonneg.mpr hw_sum
    | some i => exact hw_nonneg i
  have hw'_sum : ∑ o : Option ι, w' o = 1 := by
    rw [univ_option, Finset.sum_insertNone]
    dsimp [w']
    ring
  have hjensen := hf_cvx.map_sum_le (fun o _ => hw'_nonneg o) hw'_sum (fun o _ => Set.mem_univ (x' o))
  simp_rw [smul_eq_mul] at hjensen
  have hx_sum : ∑ o : Option ι, w' o * x' o = ∑ i, w i * x i := by
    rw [univ_option, Finset.sum_insertNone]
    dsimp [w', x']
    ring
  have hf_sum : ∑ o : Option ι, w' o * f (x' o) = (1 - ∑ i, w i) * f 0 + ∑ i, w i * f (x i) := by
    rw [univ_option, Finset.sum_insertNone]
    rfl
  rw [hx_sum, hf_sum] at hjensen
  have h_le_zero : (1 - ∑ i, w i) * f 0 ≤ 0 := by
    nlinarith [sub_nonneg.mpr hw_sum, hf_zero]
  linarith
