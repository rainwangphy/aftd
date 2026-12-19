import AFTD.Prelude
import AFTD.Kb.Physics.CvDiamondNearPerfectMass
import AFTD.Kb.Physics.CvDiamondFiveStepBoost
import AFTD.Kb.Physics.CvDiamondTwoLevels
import AFTD.Kb.Physics.CvDiamondCriticalThresholdUpper
import AFTD.Kb.Physics.CvDiamondDeficitSandwich

/-!
# cv_diamond_finite_escape

Topic: quantum_mechanics   Node: 0b8e78ba30d7

Provenance: helper lemma. Derived here for OP-3953, a question about critical diamond recursions proposed here. The parallel rule is from arXiv:2612.01750. The critical perturbations and their asymptotic comparison are a separate problem.

Suppose 0<t<1/2, N natural with N≥51/t, δ≥0 and 2^(5N) δ ≤ t²/1000. Let μ start from a probability law on [0,1] with mass at least p−δ on [1−δ,1] and at least 9/10 on [t,1], where p=(√5−1)/2. Evolving by the diamond step with four independent copies, its mean exceeds 17/20 at some j≤5N.
-/

namespace DiamondLeak
open MeasureTheory Set
lemma tailMean {μ : Measure ℝ} (h : good μ) (u : ℝ) :
    mass μ u * u ≤ mean μ := by
  letI := h.1
  have hi : Integrable (fun y : ℝ => y) μ := integr measurable_id h.2
  have hl := (integrable_const (μ:=μ) u).indicator (measurableSet_Icc (a:=u) (b:=1))
  have hb := integral_mono_ae hl hi (by
    filter_upwards [h.2] with y hy
    by_cases b : y ∈ Icc u 1
    · rw [Set.indicator_of_mem b]; exact b.1
    · rw [Set.indicator_of_notMem b]; exact hy.1)
  rw [integral_indicator_const u measurableSet_Icc] at hb
  exact hb
lemma decay {u : ℝ} (h : u ∈ Ioc (0:ℝ) (19/20)) :
    1/(u+u^2/50) + 1/51 ≤ 1/u := by
  have a := h.1
  have b := h.2
  field_simp
  nlinarith
end DiamondLeak

open MeasureTheory DiamondLeak in
theorem cv_diamond_finite_escape {t δ : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) (1/2))
    (N : ℕ) (hN : 51/t ≤ (N:ℝ)) (hδ : 0 ≤ δ) (hd : 2^(5*N)*δ ≤ t^2/1000)
    (μ : ℕ → Measure ℝ) (h0 : DiamondLeak.good (μ 0))
    (hs : ∀ n, μ (n+1) = DiamondLeak.step (μ n))
    (hp : DiamondLeak.p-δ ≤ DiamondLeak.mass (μ 0) (1-δ))
    (ht0 : 9/10 ≤ DiamondLeak.mass (μ 0) t) :
    ∃ j ≤ 5*N, 17/20 < DiamondLeak.mean (μ j) := by
  have hg (n) : DiamondLeak.good (μ n) := by
    induction n with
    | zero => exact h0
    | succ n ih => rw [hs]; exact nextGood ih
  have hh (j : ℕ) (hj : j ≤ 5*N) : 617/1000 ≤ DiamondLeak.mass (μ j) (1-t^2/1000) := by
    haveI := (hg j).1
    have ha := (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj) hδ).trans hd
    have hb : (2:ℝ)^j * δ ≤ 1/1000 := ha.trans (by nlinarith [ht.1,ht.2])
    exact le_trans (by linarith only [DiamondLeak.pBounds.1,hb] : 617/1000 ≤ p-2^j*δ)
      ((cv_diamond_near_perfect_mass μ hg hs hδ hp j hb).trans (DiamondLeak.anti _ (by linarith)))
  by_contra! no
  have aux (n : ℕ) (hn : n ≤ N) :
      ∃ u : ℝ, t ≤ u ∧ 1/u + (n:ℝ)/51 ≤ 1/t ∧ 9/10 ≤ DiamondLeak.mass (μ (5*n)) u := by
    induction n with
    | zero => exact ⟨t,le_rfl,by simp,by simpa using ht0⟩
    | succ n ih =>
      obtain ⟨u,ul,up,um⟩ := ih (by omega)
      have hu : u ∈ Set.Ioc (0:ℝ) (19/20) := by
        have a := ht.1.trans_le ul
        have b := (tailMean (hg (5*n)) u).trans (no (5*n) (by omega))
        exact ⟨a,by linarith only [b,mul_le_mul_of_nonneg_right um a.le]⟩
      have hboost := cv_diamond_five_step_boost μ hg hs (5*n) hu
        (show t^2/1000 ∈ Set.Icc (0:ℝ) (u^2/1000) from
          ⟨by positivity,by nlinarith [ht.1]⟩) (fun j _ hj => hh j (by omega)) um
      rw [Nat.mul_succ]
      exact ⟨_,by nlinarith [sq_nonneg u],by push_cast; linarith only [decay hu,up], hboost⟩
  obtain ⟨u,ul,up,_⟩ := aux N le_rfl
  rw [show 51/t=51*(1/t) by ring] at hN
  linarith only [up,hN,one_div_pos.mpr (ht.1.trans_le ul)]
