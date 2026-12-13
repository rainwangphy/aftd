import AFTD.Prelude

/-!
# finite_positive_moment_adjustment

Topic: online_algorithms   Node: 2010c32f7d82

Provenance: helper lemma. OP-3532, higher-order lattice splitting in prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting.

For square real matrices Aₙ on a finite index type converging entrywise to M with invertible determinant, and row vectors dₙ tending entrywise to vM with every coordinate of v strictly positive, there exist row vectors uₙ converging entrywise to v, eventually strictly positive and solving uₙAₙ=dₙ exactly.
-/

open Matrix Filter
open scoped Topology Matrix

theorem finite_positive_moment_adjustment {I : Type} [Fintype I] [DecidableEq I]
    {A : ℕ → Matrix I I ℝ} {M : Matrix I I ℝ} {d : ℕ → (I → ℝ)} {v : (I → ℝ)}
    (hm : IsUnit M.det) (hv : ∀ i, 0 < v i)
    (ha : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (M i j)))
    (hd : ∀ j, Tendsto (fun n => d n j) atTop (𝓝 ((v ᵥ* M) j))) :
    ∃ u : ℕ → (I → ℝ), (∀ i, Tendsto (fun n => u n i) atTop (𝓝 (v i))) ∧
      ∀ᶠ n in atTop, (∀ i, 0 < u n i) ∧ u n ᵥ* A n = d n := by
  have ht : Tendsto A atTop (𝓝 M) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_pi_nhds.mpr (ha i)
  have inv : Tendsto (fun n => (A n)⁻¹) atTop (𝓝 M⁻¹) := by
    apply (continuousAt_matrix_inv M _).tendsto.comp ht
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hm.ne_zero
  have each (i j) : Tendsto (fun n => (A n)⁻¹ i j) atTop (𝓝 (M⁻¹ i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp inv i) j
  let u (n : ℕ) : (I → ℝ) := d n ᵥ* (A n)⁻¹
  have hu (i) : Tendsto (fun n => u n i) atTop (𝓝 (v i)) := by
    have ht : Tendsto (fun n => u n i) atTop (𝓝 ((v ᵥ* M ᵥ* M⁻¹) i)) :=
      tendsto_finsetSum _ fun j _ => (hd j).mul (each j i)
    rwa [vecMul_vecMul,Matrix.mul_nonsing_inv _ hm,vecMul_one] at ht
  have det : Tendsto (fun n => (A n).det) atTop (𝓝 M.det) :=
    (continuous_id.matrix_det.tendsto M).comp ht
  refine ⟨u,hu,?_⟩
  have pos : ∀ᶠ n in atTop, ∀ i, 0 < u n i :=
    eventually_all.mpr fun i => (hu i).eventually (lt_mem_nhds (hv i))
  filter_upwards [pos,det.eventually (isOpen_ne.mem_nhds hm.ne_zero)] with n h hn
  refine ⟨h,?_⟩
  dsimp [u]
  rw [vecMul_vecMul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),vecMul_one]
