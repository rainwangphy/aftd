import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousCommonLags

/-!
# condorcet_oblivious_renewal_mixture

Topic: social_choice   Node: 93013dc8be9a

Provenance: helper lemma. IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates the separate question on fixed sampling recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/weights.md and experiments 83761–63, 83765. For background on binary renewal correlations see https://arxiv.org/abs/2108.11293. For a related scalar positivity argument see https://www.math.ru.nl/~mueger/CA-notes.pdf#page=146. This step concerns restricted rules and auxiliary sequences.

Take a nonempty topological space I, real h in (0,1), functions P,Q from the reals to the bounded continuous real functions on I, and a sequence g_n of such bounded continuous functions. Let P be analytic at every point of [0,1/h] and D(z)=1+(z−1)P(z) pointwise at least 1−h throughout this interval. Suppose Q(0)=0 and Q(z)D(z)=(1−h)((1−hz)P(z)−h) in a neighborhood of zero. The derivative of Q of order n+1 at zero is (n+1)! times g_n for every natural n. Then there exist a finite set s of natural numbers, nonnegative real weights on the natural numbers summing to one over s and η>0 such that for all x in I the weighted sum of g_i(x) over s is at most −η.
-/

open Finset Filter
open scoped Topology NNReal BoundedContinuousFunction
set_option maxHeartbeats 4800000

theorem condorcet_oblivious_renewal_mixture
    {I : Type} [TopologicalSpace I] [Nonempty I]
    (h : ℝ) (hp : 0 < h) (hl : h < 1)
    (P Q : ℝ → (I →ᵇ ℝ)) (g : ℕ → I →ᵇ ℝ)
    (ana : AnalyticOnNhd ℝ P (Set.Icc 0 (1/h)))
    (pos : ∀ z ∈ Set.Icc 0 (1/h), ∀ x, 1-h ≤ 1+(z-1)*P z x)
    (q0 : Q 0 = 0)
    (local_eq : ∀ᶠ z in 𝓝 (0:ℝ),
      Q z * (1 + (z-1) • P z) =
        (1-h) • ((1-h*z) • P z - h • (1 : I →ᵇ ℝ)))
    (coeff : ∀ n : ℕ, iteratedDeriv (n+1) Q 0 = ((n+1).factorial:ℝ) • g n) :
    ∃ (s : Finset ℕ) (w : ℕ → ℝ) (η : ℝ), 0 < η ∧ (∀ i, 0 ≤ w i) ∧
      (∑ i ∈ s, w i = 1) ∧ ∀ x, (∑ i ∈ s, w i * g i x) ≤ -η := by
  let D : ℝ → (I →ᵇ ℝ) := fun z => 1 + (z-1) • P z
  let N : ℝ → (I →ᵇ ℝ) := fun z => (1-h) • ((1-h*z) • P z - h • (1 : I →ᵇ ℝ))
  let F : ℝ → (I →ᵇ ℝ) := fun z => N z * Ring.inverse (D z)
  have d0 : 0 < 1-h := by linarith
  have hb : 0 ≤ 1/h := by positivity
  have lb (z) (hz : z ∈ Set.Icc 0 (1/h)) (x : I) : 1-h ≤ D z x := pos z hz x
  have du (z) (hz : z ∈ Set.Icc 0 (1/h)) : IsUnit (D z) := by
    have nz (x : I) : D z x ≠ 0 := (d0.trans_le (lb z hz x)).ne'
    let v : C(I,ℝ) := ⟨fun x => (D z x)⁻¹,(D z).continuous.inv₀ nz⟩
    have bd (x : I) : ‖v x‖ ≤ (1-h)⁻¹ := by
      rw [Real.norm_eq_abs]
      change |(D z x)⁻¹| ≤ _
      rw [abs_of_pos (inv_pos.mpr (d0.trans_le (lb z hz x)))]
      simpa only [one_div] using one_div_le_one_div_of_le d0 (lb z hz x)
    let W : I →ᵇ ℝ := BoundedContinuousFunction.mkOfBound v (2*(1-h)⁻¹)
      (fun x y => BoundedContinuousFunction.dist_le_two_norm' bd x y)
    have inv : D z * W = 1 := by
      ext x
      exact mul_inv_cancel₀ (nz x)
    exact ⟨⟨D z,W,inv,(mul_comm _ _).trans inv⟩,rfl⟩
  have da : AnalyticOnNhd ℝ D (Set.Icc 0 (1/h)) := by
    intro z hz
    exact analyticAt_const.add ((analyticAt_id.sub analyticAt_const).smul (ana z hz))
  have fa : AnalyticOnNhd ℝ F (Set.Icc 0 (1/h)) := by
    intro z hz
    have ah : AnalyticAt ℝ (fun x : ℝ => 1-h*x) z :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    have na : AnalyticAt ℝ N z :=
      (show AnalyticAt ℝ (fun _ : ℝ => 1-h) z from analyticAt_const).smul
        ((ah.smul (ana z hz)).sub
          (show AnalyticAt ℝ (fun _ : ℝ => h • (1:I →ᵇ ℝ)) z from analyticAt_const))
    have ai : AnalyticAt ℝ Ring.inverse (D z) := analyticAt_inverse (𝕜 := ℝ) (du z hz).unit
    exact na.mul (ai.comp (da z hz))
  have iz : (0:ℝ) ∈ Set.Icc 0 (1/h) := Set.left_mem_Icc.mpr hb
  have eq : F =ᶠ[𝓝 (0:ℝ)] Q := by
    have ev : ∀ᶠ z in 𝓝 (0:ℝ), IsUnit (D z) :=
      (da 0 iz).continuousAt.eventually (Units.isOpen.eventually_mem (du 0 iz))
    filter_upwards [ev,local_eq] with z hz he
    change Q z * D z = N z at he
    change N z * Ring.inverse (D z) = Q z
    rw [← he,mul_assoc,Ring.mul_inverse_cancel _ hz,mul_one]
  let M := ‖D (1/h)‖+1
  have mp : 0 < M := by unfold M; positivity
  have gap : 0 < (1-h)*h/M := by positivity
  refine condorcet_oblivious_common_lags (1/h) _ hb gap F fa
    (eq.eq_of_nhds.trans q0) g (fun n => (eq.iteratedDeriv_eq _).trans (coeff n)) ?_
  intro x
  have it : 1/h ∈ Set.Icc 0 (1/h) := Set.right_mem_Icc.mpr hb
  have fe : F (1/h) * D (1/h) = N (1/h) :=
    Ring.inverse_mul_cancel_right _ _ (du _ it)
  have point : F (1/h) x * D (1/h) x = -(1-h)*h := by
    have a := congrArg (fun y : I →ᵇ ℝ => y x) fe
    change F (1/h) x * D (1/h) x = (1-h)*((1-h*(1/h))*P (1/h) x - h*1) at a
    rw [mul_one_div_cancel hp.ne'] at a
    linarith
  have up : D (1/h) x ≤ M :=
    ((D (1/h)).apply_le_norm x).trans (le_add_of_nonneg_right zero_le_one)
  rw [← neg_div,le_div_iff₀ mp]
  have ln : F (1/h) x ≤ 0 := nonpos_of_mul_nonpos_left
    (point.le.trans (by nlinarith)) (d0.trans_le (lb _ it x))
  linarith only [point,mul_le_mul_of_nonpos_left up ln]
