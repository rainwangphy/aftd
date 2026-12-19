import AFTD.Prelude
import AFTD.Kb.Physics.CvDiamondTwoLevels
import AFTD.Kb.Physics.CvDiamondDeficitSandwich

/-!
# cv_diamond_five_step_boost

Topic: quantum_mechanics   Node: c62cfc47d289

Provenance: helper lemma. Derived here for OP-3953, a question about critical diamond recursions proposed here. The parallel rule is from arXiv:2612.01750. The critical perturbations and their asymptotic comparison are a separate problem.

Suppose μ is a sequence of probability laws on [0,1] evolving by the independent four-copy diamond step, 0<u≤19/20 and 0≤d≤u²/1000. If the mass on [1−d,1] is at least 617/1000 at steps n through n+4, and the mass on [u,1] is at least 9/10 at step n, the mass on [u+u²/50,1] at step n+5 is at least 9/10.
-/

open MeasureTheory Set DiamondLeak in
theorem cv_diamond_five_step_boost (μ : ℕ → Measure ℝ)
    (hg : ∀ n, DiamondLeak.good (μ n)) (hs : ∀ n, μ (n+1) = DiamondLeak.step (μ n))
    (n : ℕ) {u d : ℝ} (hu : u ∈ Ioc (0:ℝ) (19/20)) (hd : d ∈ Icc (0:ℝ) (u^2/1000))
    (hi : ∀ j, n ≤ j → j < n+5 → 617/1000 ≤ DiamondLeak.mass (μ j) (1-d))
    (h : 9/10 ≤ DiamondLeak.mass (μ n) u) :
    9/10 ≤ DiamondLeak.mass (μ (n+5)) (u+u^2/50) := by
  have hl := hu.1
  have hu' := hu.2
  have hd' := hd.2
  have hn := hd.1
  have du : d ≤ 1/1000 := by nlinarith
  have h1 := (cv_diamond_two_levels (hg n) hl (by linarith : u ≤ 1-d)
    (by norm_num) (by norm_num) (hi n le_rfl (by omega)) h).2.2
  rw [← hs n] at h1
  let a := u+u^2/40
  have a1 : a ≤ 99/100 := by unfold a; nlinarith
  have a2 : u ≤ a := by unfold a; nlinarith
  have x : 738/1000 ≤ DiamondLeak.mass (μ (n+1)) a := by
    haveI := (hg (n+1)).1
    refine le_trans (by norm_num : (738:ℝ)/1000 ≤
      2*(617/1000)^2-((617/1000)^2)^2+((617/1000)*(2*(9/10)-(617/1000))-(617/1000)^2)^2)
      (h1.trans (DiamondLeak.anti _ (le_min (by nlinarith) ?_)))
    let v := (1-d)*u
    have vu : v ≤ u := by unfold v; nlinarith
    have v0 : 9/10*u ≤ v := by unfold v; nlinarith
    have vl : u-u^2/1000 ≤ v := by unfold v; nlinarith
    have vb : (9/10*u)^2 ≤ v^2 := by nlinarith
    change a ≤ v+v^2*(1-v)
    unfold a
    nlinarith only [vl,vb,mul_le_mul_of_nonneg_left
      (show (1:ℝ)/20 ≤ 1-v by linarith) (sq_nonneg v),sq_nonneg u]
  have prop (j : ℕ) (jl : n ≤ j) (ju : j < n+5) {b w w' : ℝ} (hb : 0 < b) (ba : b ≤ a)
      (wl : 617/1000 ≤ w) (wh : w ≤ DiamondLeak.mass (μ j) b)
      (goal : w' ≤ 2*((617/1000)*(2*w-617/1000))-((617/1000)*(2*w-617/1000))^2) :
      w' ≤ DiamondLeak.mass (μ (j+1)) (b-d) := by
    haveI := (hg (j+1)).1
    have he := (cv_diamond_two_levels (hg j) hb (by linarith : b ≤ 1-d)
      (by norm_num) wl (hi j jl ju) wh).2.1
    rw [← hs j] at he
    exact goal.trans (he.trans (DiamondLeak.anti _ (by nlinarith)))
  have a3 : 4*d < a := by nlinarith
  have y : 779/1000 ≤ DiamondLeak.mass (μ (n+2)) (a-d) :=
    prop (n+1) (by omega) (by omega) (by linarith) le_rfl (by norm_num) x (by norm_num)
  have z : 824/1000 ≤ DiamondLeak.mass (μ (n+3)) (a-d-d) :=
    prop (n+2) (by omega) (by omega) (by linarith) (by linarith) (by norm_num) y (by norm_num)
  have l : 867/1000 ≤ DiamondLeak.mass (μ (n+4)) (a-d-d-d) :=
    prop (n+3) (by omega) (by omega) (by linarith) (by linarith) (by norm_num) z (by norm_num)
  have k : 9/10 ≤ DiamondLeak.mass (μ (n+5)) (a-d-d-d-d) :=
    prop (n+4) (by omega) (by omega) (by linarith) (by linarith) (by norm_num) l (by norm_num)
  haveI := (hg (n+5)).1
  exact k.trans (DiamondLeak.anti _ (by unfold a; nlinarith))
