import AFTD.Prelude
import AFTD.Kb.Tcs.RowEntropyPowerLower
import AFTD.Kb.Tcs.OddCofactorPowerSums
import AFTD.Kb.Tcs.OddCofactorMomentGap

/-!
# odd_cofactor_packing_rigid

Topic: graphs   Node: 6737a556daac

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. The normalized model tests the cofactor demands of two prime groups at every scale.

For arbitrary types I,J take positive real-valued families x on I and y on J each summing to one. Suppose the sums of x(i) log(2x(i)) and y(j) log(2y(j)) converge to nonnegative values. An injection f from (I×J)×ℕ to ℕ satisfies x(i)y(j)·2/(2k+1) ≤ 1/(f((i,j),k)+1) at every triple. Then f is onto and every one of the inequalities is an equality.
-/

open Filter Topology in
theorem odd_cofactor_packing_rigid {ι κ : Type} (x : ι → ℝ) (y : κ → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (sx : HasSum x 1) (sy : HasSum y 1)
    {a b : ℝ} (da : HasSum (fun i => x i * Real.log (2*x i)) a) (ha : 0 ≤ a)
    (db : HasSum (fun j => y j * Real.log (2*y j)) b) (hb : 0 ≤ b)
    (f : (ι × κ) × ℕ → ℕ) (hf : Function.Injective f)
    (fit : ∀ u : (ι × κ) × ℕ, (x u.1.1 * y u.1.2) * (2 / (2*(u.2:ℝ)+1)) ≤
      1/((f u:ℝ)+1)) :
    Function.Surjective f ∧ ∀ u : (ι × κ) × ℕ, (x u.1.1 * y u.1.2) *
      (2 / (2*(u.2:ℝ)+1)) = 1/((f u:ℝ)+1) := by
  classical
  let d (u : (ι × κ) × ℕ) := (x u.1.1 * y u.1.2) * (2 / (2*(u.2:ℝ)+1))
  let A : ℕ → ℝ := Function.extend f d 0
  let B (n : ℕ) := 1/((n:ℝ)+1)
  have dv (u) : A (f u) = d u := hf.extend_apply _ _ _
  have missing (n) (h : ¬ ∃ u, f u = n) : A n = 0 := Function.extend_apply' _ _ _ h
  have Aprop (n : ℕ) : 0 ≤ A n ∧ A n ≤ B n := by
    by_cases he : ∃ u, f u = n
    · obtain ⟨u,rfl⟩ := he
      rw [dv]
      refine ⟨?_,fit u⟩
      exact mul_nonneg (mul_nonneg (hx _).le (hy _).le) (by positivity)
    rw [missing _ he]
    exact ⟨le_rfl,by dsimp [B]; positivity⟩
  have gap (n : ℕ) (s : ℝ) (hs : 1 < s) :
      (B n)^s - (A n)^s ≤ (2:ℝ)^s-2 := by
    obtain ⟨X,hX,lX⟩ := row_entropy_power_lower x hx sx da ha hs
    obtain ⟨Y,hY,lY⟩ := row_entropy_power_lower y hy sy db hb hs
    obtain ⟨Z,O,hZ,hO,he,hc⟩ := odd_cofactor_power_sums hs
    have xp (i) := Real.rpow_nonneg (hx i).le s
    have yp (i) := Real.rpow_nonneg (hy i).le s
    have hxy := hX.mul hY (hX.summable.mul_of_nonneg hY.summable xp yp)
    have hprod := hxy.mul hO (hxy.summable.mul_of_nonneg hO.summable
      (fun i => mul_nonneg (xp _) (yp _)) (fun _ => by positivity))
    have has : HasSum (fun n => (A n)^s) (X*Y*O) := by
      apply (hf.hasSum_iff (f:=fun n => (A n)^s) ?_).mp
      · apply hprod.congr_fun
        intro u
        simp only [Function.comp_apply, dv,d]
        rw [Real.mul_rpow (mul_nonneg (hx _).le (hy _).le) (by positivity),
          Real.mul_rpow (hx _).le (hy _).le]
      intro m hm
      change (A m)^s = 0
      rw [missing m hm, Real.zero_rpow (by linarith : s ≠ 0)]
    have diff : HasSum (fun m => (B m)^s - (A m)^s) (Z-X*Y*O) := hZ.sub has
    have hle := diff.summable.le_tsum n (fun m _ => sub_nonneg.mpr
      (Real.rpow_le_rpow (Aprop m).1 (Aprop m).2 (by linarith : 0 ≤ s)))
    rw [diff.tsum_eq] at hle
    have hO' : 0 ≤ O := by rw [← hO.tsum_eq]; exact tsum_nonneg fun _ => by positivity
    have ht : 2 ≤ (2:ℝ)^s := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show (1:ℝ) ≤ 2 by norm_num) hs.le
    exact hle.trans (odd_cofactor_moment_gap ht lX lY hO' he hc)
  have tight (n : ℕ) : A n = B n := by
    have hl : ContinuousAt (fun s : ℝ => (B n)^s - (A n)^s) 1 :=
      (Real.continuousAt_const_rpow' (a:=B n) one_ne_zero).sub
        (Real.continuousAt_const_rpow' (a:=A n) one_ne_zero)
    have hr : ContinuousAt (fun s : ℝ => (2:ℝ)^s-2) 1 := by fun_prop (disch := norm_num)
    have hle := le_of_tendsto_of_tendsto
      (hl.continuousWithinAt (s:=Set.Ioi 1)) (hr.continuousWithinAt (s:=Set.Ioi 1))
      (show ∀ᶠ s in 𝓝[>] (1:ℝ), (B n)^s - (A n)^s ≤ (2:ℝ)^s-2 by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact gap n s hs)
    simp only [Real.rpow_one] at hle
    exact le_antisymm (Aprop n).2 (by linarith)
  constructor
  · intro n
    by_contra hn
    have h := (missing n hn).symm.trans (tight n)
    exact (ne_of_gt (show 0 < B n by dsimp [B]; positivity)) h.symm
  intro u
  exact (dv u).symm.trans (tight _)
