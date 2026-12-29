import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableCubicEqualitySquare

/-!
# flat_observable_product_trace_projection

Topic: quantum   Node: 36631dd17b2b

Provenance: helper lemma. OP-4066. Apply to Z=I+rT for the joint projected product matrix of flat_observable_spectral_rounding with h=1+t(t+3)−r. The trace equality is the second moment of T.

If a positive semidefinite complex square matrix Z is bounded above by h times the identity, h>0, and tr(Z²)=h tr Z, its trace is a nonnegative integer multiple of h.
-/

open scoped ComplexOrder
open Matrix Unitary

theorem flat_observable_product_trace_projection {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z : Matrix ι ι ℂ) (h : ℝ) (hp : 0 < h)
    (hz : open scoped ComplexOrder in Z.PosSemidef) (hu : open scoped ComplexOrder in ((h : ℂ) • (1 : Matrix ι ι ℂ) - Z).PosSemidef)
    (ht : (Z*Z).trace=(h : ℂ)*Z.trace) :
    ∃ n : ℕ, Z.trace=(h : ℂ)*(n : ℂ) := by
  have hu_diag : (Matrix.diagonal (fun j : ι => ((h - hz.1.eigenvalues j : ℝ) : ℂ))).PosSemidef := by
    have h_conj : conjStarAlgAut ℂ (Matrix ι ι ℂ) (star hz.1.eigenvectorUnitary)
        ((h : ℂ) • (1 : Matrix ι ι ℂ) - Z) =
        Matrix.diagonal (fun j : ι => ((h - hz.1.eigenvalues j : ℝ) : ℂ)) := by
      rw [map_sub, map_smul, map_one, Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [← h_conj, conjStarAlgAut_apply]
    exact isUnit_coe.posSemidef_star_right_conjugate_iff.mpr hu
  have h_le : ∀ i : ι, hz.1.eigenvalues i ≤ h := by
    intro i
    have hd := Matrix.posSemidef_diagonal_iff.mp hu_diag i
    have h_nonneg : 0 ≤ h - hz.1.eigenvalues i := Complex.zero_le_real.mp hd
    linarith
  have htrace_sq : (Z * Z).trace = ∑ i : ι, ((hz.1.eigenvalues i : ℂ) ^ 2) := by
    conv_lhs => rw [hz.1.spectral_theorem]
    rw [← map_mul, conjStarAlgAut_apply, Matrix.trace_mul_cycle, coe_star_mul_self,
      one_mul, Matrix.diagonal_mul_diagonal', Matrix.trace_diagonal]
    simp [pow_two]
  have htrace : Z.trace = ∑ i : ι, (hz.1.eigenvalues i : ℂ) := hz.1.trace_eq_sum_eigenvalues
  have h_sum : ∑ i : ι, (hz.1.eigenvalues i * (h - hz.1.eigenvalues i)) = 0 := by
    have h_eq : (∑ i : ι, ((hz.1.eigenvalues i * (h - hz.1.eigenvalues i) : ℝ) : ℂ)) = 0 := by
      calc
        _ = (h : ℂ) * (∑ i : ι, (hz.1.eigenvalues i : ℂ)) - (∑ i : ι, ((hz.1.eigenvalues i : ℂ) ^ 2)) := by
          simp only [Complex.ofReal_mul, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, pow_two]
          rw [Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
        _ = (h : ℂ) * Z.trace - (Z * Z).trace := by rw [htrace, htrace_sq]
        _ = 0 := by rw [ht, sub_self]
    have h_re := congr_arg Complex.re h_eq
    rwa [← Complex.ofReal_sum, Complex.ofReal_re] at h_re
  have heig : ∀ i : ι, hz.1.eigenvalues i = 0 ∨ hz.1.eigenvalues i = h := by
    intro i
    have h_nonneg : ∀ j : ι, 0 ≤ hz.1.eigenvalues j * (h - hz.1.eigenvalues j) := fun j =>
      mul_nonneg (hz.eigenvalues_nonneg j) (sub_nonneg.mpr (h_le j))
    have h_zero : hz.1.eigenvalues i * (h - hz.1.eigenvalues i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h_nonneg j)).mp h_sum i (Finset.mem_univ i)
    cases mul_eq_zero.mp h_zero with
    | inl h0 => left; exact h0
    | inr h1 => right; linarith
  classical
  let s := Finset.univ.filter (fun i => hz.1.eigenvalues i = h)
  refine ⟨s.card, ?_⟩
  have h_split : (∑ i : ι, (hz.1.eigenvalues i : ℂ)) = ∑ i ∈ s, (h : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => hz.1.eigenvalues i = h)]
    have h_zero : ∑ i ∈ Finset.univ.filter (fun i => ¬hz.1.eigenvalues i = h), (hz.1.eigenvalues i : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      cases heig x with
      | inl h0 => simp [h0]
      | inr hh => exact False.elim (hx hh)
    rw [h_zero, add_zero]
    exact Finset.sum_congr rfl (fun x hx => by simp only [s, Finset.mem_filter] at hx; rw [hx.2])
  calc
    Z.trace = ∑ i : ι, (hz.1.eigenvalues i : ℂ) := hz.1.trace_eq_sum_eigenvalues
    _ = ∑ i ∈ s, (h : ℂ) := h_split
    _ = (h : ℂ) * (s.card : ℂ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
