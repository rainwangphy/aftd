import AFTD.Prelude
import AFTD.Kb.Physics.CvDiamondMovingTail
import AFTD.Kb.Physics.CvDiamondFiveStepBoost
import AFTD.Kb.Physics.CvDiamondFiniteEscape
import AFTD.Kb.Physics.CvDiamondTwoLevels
import AFTD.Kb.Physics.CvDiamondDeficitSandwich
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# cv_diamond_tail_escape

Topic: quantum_mechanics   Node: 58079b311dc7

Provenance: helper lemma. Derived here for OP-3953, a question about critical diamond recursions proposed here. The parallel rule is from arXiv:2612.01750. The critical perturbations and their asymptotic comparison are a separate problem.

Let 0<t≤b<1/1000 and N,K be natural numbers with 1/t≤N(1−42b) and 51/(b/2)≤K. Let μ be probability laws on [0,1] following the independent diamond recursion with initial mass one on [t,1]. If the mass on [1−bt²/10000,1] is at least 6179/10000 for every step from 0 through N+5K, then some step by N+5K has mean greater than 17/20.
-/

namespace DiamondLeak
open MeasureTheory
lemma finishPhase {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) (1/2))
    (N : ℕ) (hN : 51/t ≤ (N:ℝ))
    (μ : ℕ → Measure ℝ) (hg : ∀ n, good (μ n))
    (hs : ∀ n, μ (n+1) = step (μ n))
    (hh : ∀ j ≤ 5*N, 617/1000 ≤ mass (μ j) (1-t^2/1000))
    (ht0 : 9/10 ≤ mass (μ 0) t) :
    ∃ j ≤ 5*N, 17/20 < mean (μ j) := by
  by_contra! no
  have aux (n : ℕ) (hn : n ≤ N) :
      ∃ u : ℝ, t ≤ u ∧ 1/u + (n:ℝ)/51 ≤ 1/t ∧ 9/10 ≤ mass (μ (5*n)) u := by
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
lemma advance {u b : ℝ} (hu : u ∈ Set.Ioc (0:ℝ) b) (hb : b ∈ Set.Ioo (0:ℝ) (1/1000)) :
    u ≤ raise u b ∧ 1/(raise u b) + (1-42*b) ≤ 1/u := by
  have h := hu.1
  have g := hu.2
  have a := hb.1
  have c := hb.2
  have inc : 0 ≤ (1-40*b)*u^2 := mul_nonneg (by linarith) (sq_nonneg u)
  have he : 1-42*b ≤ (1-40*b)/(1+(1-40*b)*u) := by
    have k : 0 < 1-40*b := by linarith
    apply (le_div_iff₀ (by positivity : 0 < 1+(1-40*b)*u)).mpr
    have m : (1-40*b)*u ≤ b := by nlinarith
    nlinarith only [m,mul_nonneg a.le (mul_pos k h).le,a]
  unfold raise
  constructor
  · linarith
  have r : 0 < 1-40*b := by linarith
  refine (add_le_add le_rfl he).trans_eq ?_
  rw [show u+(1-40*b)*u^2=u*(1+(1-40*b)*u) by ring]
  field_simp
  <;> ring
end DiamondLeak

open MeasureTheory Set DiamondLeak in
theorem cv_diamond_tail_escape {t b : ℝ} (ht : t ∈ Ioc (0:ℝ) b)
    (hb : b ∈ Ioo (0:ℝ) (1/1000)) (N K : ℕ)
    (hN : 1/t ≤ (N:ℝ)*(1-42*b)) (hK : 51/(b/2) ≤ (K:ℝ))
    (μ : ℕ → Measure ℝ) (hg : ∀ n, DiamondLeak.good (μ n))
    (hs : ∀ n, μ (n+1) = DiamondLeak.step (μ n))
    (hh : ∀ j ≤ N+5*K, 6179/10000 ≤ DiamondLeak.mass (μ j) (1-b*t^2/10000))
    (h0 : DiamondLeak.mass (μ 0) t = 1) :
    ∃ j ≤ N+5*K, 17/20 < DiamondLeak.mean (μ j) := by
  have h := ht.1
  have g := ht.2
  have a := hb.1
  have c := hb.2
  have hm : b*t^2/10000 ≤ (b/2)^2/1000 := by
    nlinarith [mul_le_of_le_one_left (sq_nonneg t) (show b ≤ 1 by linarith)]
  by_contra! no
  have short (i : ℕ) (hi : i ≤ N) {u : ℝ} (hw : DiamondLeak.band (μ i) u b) : u ≤ b := by
    by_contra! u1
    haveI := (hg i).1
    have hw' : 957/1000 ≤ DiamondLeak.mass (μ i) ((1-28*b)*u) := by
      convert hw 14 le_rfl using 1
      · norm_num [DiamondLeak.weight]
      · norm_num
    have hm' : 9/10 ≤ DiamondLeak.mass (μ i) (b/2) :=
      le_trans (by norm_num : (9:ℝ)/10 ≤ 957/1000)
        (hw'.trans (DiamondLeak.anti _ (by nlinarith [mul_le_mul_of_nonneg_left u1.le (show 0 ≤ 1-28*b by linarith)])))
    have high (j : ℕ) (hj : j ≤ 5*K) : 617/1000 ≤ DiamondLeak.mass (μ (i+j)) (1-(b/2)^2/1000) := by
      haveI := (hg (i+j)).1
      exact le_trans (by norm_num : (617:ℝ)/1000 ≤ 6179/10000)
        ((hh (i+j) (by omega)).trans (DiamondLeak.anti _ (by linarith only [hm])))
    obtain ⟨j,hj,jm⟩ := finishPhase ⟨by linarith,by linarith⟩ K hK (fun j => μ (i+j))
      (fun j => hg _) (fun j => by rw [← Nat.add_assoc,hs]) high (by simpa)
    exact (no _ (show i+j ≤ N+5*K by omega)).not_gt jm
  have aux (i : ℕ) (hi : i ≤ N) :
      ∃ u : ℝ, t ≤ u ∧ 1/u + (i:ℝ)*(1-42*b) ≤ 1/t ∧ DiamondLeak.band (μ i) u b := by
    induction i with
    | zero =>
      haveI := (hg 0).1
      refine ⟨t,le_rfl,by simp,fun j hj => (weightRange j hj).2.trans ?_⟩
      rw [← h0]
      exact DiamondLeak.anti _ (mul_le_of_le_one_left h.le (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) a.le]))
    | succ i ih =>
      obtain ⟨u,ul,up,hw⟩ := ih (by omega)
      have hu : u ∈ Ioc (0:ℝ) b := ⟨h.trans_le ul,short i (by omega) hw⟩
      have hd : b*t^2/10000 ∈ Icc (0:ℝ) (b*u^2) :=
        ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le ul 2) a.le, mul_nonneg a.le (sq_nonneg u)]⟩
      have j := cv_diamond_moving_tail (hg i) hu hb hd (hh i (by omega)) hw
      rw [hs]
      exact ⟨_,ul.trans (DiamondLeak.advance hu hb).1,by push_cast;linarith only [up,(DiamondLeak.advance hu hb).2],j⟩
  obtain ⟨u,ul,up,_⟩ := aux N le_rfl
  linarith only [up,hN,one_div_pos.mpr (h.trans_le ul)]
