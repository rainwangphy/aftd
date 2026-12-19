import AFTD.Prelude
import AFTD.Kb.Physics.CvDiamondTwoLevels
import AFTD.Kb.Physics.CvDiamondCriticalThresholdUpper
import AFTD.Kb.Physics.CvDiamondDeficitSandwich

/-!
# cv_diamond_near_perfect_mass

Topic: quantum_mechanics   Node: f5ca51f84371

Provenance: helper lemma. Derived here for OP-3953, a question about critical diamond recursions proposed here. The parallel rule is from arXiv:2612.01750. The critical perturbations and their asymptotic comparison are a separate problem.

For a sequence μ of probability laws on [0,1] evolving by the independent four-copy diamond step, put p=(√5−1)/2. If the mass of μ₀ on [1−δ,1] is at least p−δ for δ≥0, then at every n with 2^n δ ≤ 1/1000, the mass on [1−2^n δ,1] at step n is at least p−2^n δ.
-/

namespace DiamondLeak
open MeasureTheory Set
lemma pBounds : 618/1000 < p ∧ p < 62/100 := by
  constructor
  · nlinarith [golden.1,golden.2.1]
  · nlinarith [golden.1,golden.2.1]

lemma recurrence {d : ℝ} (h : d ∈ Icc (0:ℝ) (1/1000)) :
    p - 2*d ≤ 2*(p-d)^2-((p-d)^2)^2 := by
  let x := p-d
  have x1 : 617/1000 ≤ x := by unfold x; linarith [pBounds.1,h.2]
  have x2 : x ≤ p := by unfold x; linarith [h.1]
  have d1 : p^2-x^2 ≤ (5/4)*d := by
    unfold x; nlinarith [mul_le_mul_of_nonneg_right pBounds.2.le h.1,sq_nonneg d]
  have d2 : 2-p^2-x^2 ≤ 8/5 := by nlinarith [pBounds.1]
  have hb := mul_le_mul d1 d2 (by nlinarith [pBounds.2] : 0 ≤ 2-p^2-x^2)
    (by linarith [h.1] : 0 ≤ 5/4*d)
  have hp : 2*p^2-(p^2)^2=p := by rw [show p^2=1-p by linarith [golden.1]]; nlinarith [golden.1]
  change p - 2*d ≤ 2*x^2-(x^2)^2
  linarith only [hb,hp]
end DiamondLeak

open MeasureTheory DiamondLeak in
theorem cv_diamond_near_perfect_mass (μ : ℕ → Measure ℝ)
    (hg : ∀ n, DiamondLeak.good (μ n)) (hs : ∀ n, μ (n+1) = DiamondLeak.step (μ n))
    {δ : ℝ} (hn : 0 ≤ δ) (h0 : DiamondLeak.p-δ ≤ DiamondLeak.mass (μ 0) (1-δ))
    (n : ℕ) (he : 2^n*δ ≤ 1/1000) :
    DiamondLeak.p-2^n*δ ≤ DiamondLeak.mass (μ n) (1-2^n*δ) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [pow_succ',mul_assoc] at he ⊢
    haveI := (hg (n+1)).1
    have e : 2^n*δ ∈ Set.Icc (0:ℝ) (1/1000) := ⟨by positivity,by linarith⟩
    have a := ih e.2
    have x := (cv_diamond_two_levels (hg n) (by linarith [e.2])
      le_rfl (by linarith [e.2,DiamondLeak.pBounds.1]) le_rfl a a).1
    rw [← hs n] at x
    exact (recurrence e).trans (x.trans (DiamondLeak.anti _ (by nlinarith [sq_nonneg (2^n*δ)])))
