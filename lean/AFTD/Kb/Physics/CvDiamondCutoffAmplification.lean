import AFTD.Prelude
import AFTD.Kb.Physics.CvDiamondTruncatedMoments
import AFTD.Kb.Physics.CvDiamondNearPerfectMass
import AFTD.Kb.Physics.CvDiamondSuccessIffMeanTendstoOne
import AFTD.Kb.Physics.CvDiamondCriticalThresholdUpper
import AFTD.Kb.Physics.CvDiamondDeficitSandwich
import AFTD.Kb.Tcs.G

/-!
# cv_diamond_cutoff_amplification

Topic: quantum_mechanics   Node: 279a474ef4ea

Provenance: helper lemma. Derived here for OP-3953, a question about critical diamond recursions proposed here. The parallel rule is from arXiv:2612.01750. The critical perturbations and their asymptotic comparison are a separate problem.

Let p=(√5−1)/2. Suppose μ starts from a probability law on [0,1], evolves by independent diamond steps and has mean above 17/20 at some finite step. For t>0 assume the initial mass strictly above t is at most p. For every 0<b<1/100 and natural N with N+1/b≤1/t, the product of ((2p−b)(2p−2b))^N and the difference between p and the initial integral of x times the indicator of x>t is at most b.
-/

namespace DiamondLeak
open MeasureTheory Set Filter Topology
noncomputable section
def gain (b : ℝ) := (2*p-b)*(2*p-2*b)
lemma gain_gt {b : ℝ} (hb : b ∈ Ioo (0:ℝ) (1/100)) : 1 < gain b := by
  unfold gain
  have h1 : (6:ℝ)/5 < 2*p-b := by linarith [hb.2,pBounds.1]
  have h2 : (6:ℝ)/5 < 2*p-2*b := by linarith [hb.2,pBounds.1]
  nlinarith
lemma fixed : 2*p^2-(p^2)^2=p := by
  rw [show p^2=1-p by linarith [golden.1]]
  nlinarith [golden.1]

lemma control {μ : Measure ℝ} (h : good μ) {a : ℝ} (al : 0 ≤ a) :
    0 ≤ avg μ (flag a) ∧ avg μ (score a) ≤ avg μ (flag a) ∧
    mean μ ≤ avg μ (score a)+a := by
  letI := h.1
  have ih := avgInt h (flagTest a)
  have is' := avgInt h (scoreTest a)
  have im : Integrable (fun x : ℝ => x) μ := integr measurable_id h.2
  refine ⟨integral_nonneg_of_ae (h.2.mono fun x hx => ((flagTest a).2 x hx).1),?_,?_⟩
  · apply integral_mono_ae is' ih
    filter_upwards [h.2] with x hx
    unfold score flag
    split
    · exact hx.2
    · exact le_rfl
  · have h1 : mean μ ≤ ∫ x, (score a x + a) ∂μ := by
      apply integral_mono_ae im (is'.add (integrable_const _))
      filter_upwards with x
      change x ≤ score a x + a
      unfold score
      split <;> linarith
    rw [integral_add is' (integrable_const _),integral_const,probReal_univ,one_smul] at h1
    exact h1

lemma distort {μ : Measure ℝ} (h : good μ) {a b : ℝ}
    (ha : a ∈ Ioc (0:ℝ) b) (hb : b ∈ Ioo (0:ℝ) (1/100))
    (hm : p < mean μ) (hf : avg μ (flag a) ≤ p) :
    avg (step μ) (flag (a/(1-a))) ≤ p ∧
    gain b * (p-avg μ (score a)) ≤ p-avg (step μ) (score (a/(1-a))) := by
  let r := avg μ (score a)
  let l := avg μ (flag a)
  have a0 := ha.1
  have ab := ha.2
  have b1 := hb.2
  have p1 := pBounds.1
  have p2 := pBounds.2
  obtain ⟨il,ir,hh⟩ := control h a0.le
  have rh : r ≤ p := ir.trans hf
  have rl : p-b ≤ r := by unfold r; linarith
  have rp : 0 ≤ r := by linarith
  have sh : r^2 ≤ p^2 := pow_le_pow_left₀ rp rh 2
  have sl : l^2 ≤ p^2 := pow_le_pow_left₀ il hf 2
  obtain ⟨fl,fr⟩ := cv_diamond_truncated_moments h (show a ∈ Ico (0:ℝ) 1 from ⟨a0.le,by linarith⟩)
  constructor
  · refine fl.trans ?_
    change 2*l^2-(l^2)^2 ≤ p
    have z : 0 ≤ 2-p^2-l^2 := by nlinarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr sl) z,fixed]
  · have f : 2*p-2*b ≤ 2-p^2-r^2-2*a := by linarith only [golden.1,ab,sh]
    have g : gain b ≤ (p+r)*(2-p^2-r^2-2*a) :=
      mul_le_mul (by linarith : 2*p-b ≤ p+r) f (by linarith) (by linarith)
    have i := mul_le_mul_of_nonneg_right g (sub_nonneg.mpr rh)
    change avg (step μ) (score (a/(1-a))) ≤ 2*r^2-(r^2)^2+a*(2*l^2-2*r^2) at fr
    change gain b * (p-r) ≤ _
    nlinarith only [fr,i,fixed,mul_le_mul_of_nonneg_left sl a0.le]

lemma always {μ : ℕ → Measure ℝ} (hg : ∀ n, good (μ n)) (hs : ∀ n, μ (n+1)=step (μ n))
    (hit : ∃ j, 17/20 < mean (μ j)) (n : ℕ) : p < mean (μ n) := by
  by_contra! h
  have h1 (i : ℕ) : mean (μ (i+n)) ≤ p := by
    induction i with
    | zero => simpa
    | succ i ih => rw [Nat.succ_add,hs]; exact barrier (hg _) ih
  have k := (cv_diamond_success_iff_mean_tendsto_one μ (hg 0) hs).mp hit
  have l := (tendsto_add_atTop_iff_nat n).mpr k
  have h2 := le_of_tendsto l (Eventually.of_forall h1)
  linarith [pBounds.2]
end
end DiamondLeak

open MeasureTheory DiamondLeak in
theorem cv_diamond_cutoff_amplification {μ : ℕ → Measure ℝ}
    (h0 : DiamondLeak.good (μ 0)) (hs : ∀ n, μ (n+1) = DiamondLeak.step (μ n))
    (hit : ∃ j, 17/20 < DiamondLeak.mean (μ j))
    {t b : ℝ} (ht : 0 < t) (hb : b ∈ Set.Ioo (0:ℝ) (1/100))
    (h : DiamondLeak.avg (μ 0) (DiamondLeak.flag t) ≤ DiamondLeak.p)
    (N : ℕ) (hN : (N:ℝ)+1/b ≤ 1/t) :
    (DiamondLeak.gain b)^N * (DiamondLeak.p-DiamondLeak.avg (μ 0) (DiamondLeak.score t)) ≤ b := by
  have hg (n) : DiamondLeak.good (μ n) := by
    induction n with
    | zero => exact h0
    | succ n ih => rw [hs]; exact nextGood ih
  let a (i : ℕ) := 1/(1/t-(i:ℝ))
  have ha (i : ℕ) (hi : i ≤ N) : a i ∈ Set.Ioc (0:ℝ) b := by
    have e : 1/b ≤ 1/t-(i:ℝ) := by linarith [(Nat.cast_le.mpr hi : (i:ℝ) ≤ N)]
    have g := one_div_pos.mpr hb.1
    exact ⟨one_div_pos.mpr (g.trans_le e),by simpa [a] using one_div_le_one_div_of_le g e⟩
  have he (i : ℕ) (hi : i < N) : a (i+1) = a i/(1-a i) := by
    have x : 0 < 1/t-(i:ℝ) := one_div_pos.mp (ha i hi.le).1
    unfold a
    push_cast
    rw [show 1/t-((i:ℝ)+1) = 1/t-i-1 by ring]
    generalize 1/t-(i:ℝ) = v at *
    rw [show 1-1/v=(v-1)/v by field_simp,div_div_div_cancel_right₀ x.ne']
  have aux (i : ℕ) (hi : i ≤ N) :
      DiamondLeak.avg (μ i) (DiamondLeak.flag (a i)) ≤ p ∧
      DiamondLeak.gain b ^ i * (p-DiamondLeak.avg (μ 0) (DiamondLeak.score t)) ≤ p-DiamondLeak.avg (μ i) (DiamondLeak.score (a i)) := by
    induction i with
    | zero => simpa [a] using h
    | succ i ih =>
      obtain ⟨hf,hw⟩ := ih (by omega)
      obtain ⟨hl,hh⟩ := distort (hg i) (ha i (by omega)) hb (DiamondLeak.always hg hs hit i) hf
      rw [he i (by omega),hs,pow_succ',mul_assoc]
      exact ⟨hl,(mul_le_mul_of_nonneg_left hw (by linarith [DiamondLeak.gain_gt hb])).trans hh⟩
  refine (aux N le_rfl).2.trans ?_
  linarith only [(DiamondLeak.control (hg N) (ha N le_rfl).1.le).2.2, (ha N le_rfl).2,DiamondLeak.always hg hs hit N]
