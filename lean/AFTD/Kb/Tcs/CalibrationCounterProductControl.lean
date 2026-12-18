import AFTD.Prelude
import AFTD.Kb.Tcs.CalibrationWealthIntervalBound

/-!
# calibration_counter_product_control

Topic: online_algorithms   Node: dfbe92f86773

Provenance: helper lemma. Helper for OP-3720, arXiv:2612.20611 Sections 3 and 6 and Appendix A. Rational local mixtures for controlling interval products, experiment 66913.

Let z be a counter initially zero, with T updates of absolute value at most one and errors e of absolute value at most one. For 0 < w ≤ 1 and θ ≥ 0, each increment minus its error is at most 3w/2, at least w/3 when starting at z ≤ 1 and ending below zero (vacuous for nonnegative clipped counters), and at most −w/3 when starting at z ≥ θ. Suppose on every consecutive update interval both products of 1 ± (w/16)e are at most M. Put L = log(M)/(w/16). Then −L ≤ z ≤ θ+1+L at all times and every climb from z ≤ 1 to z ≥ θ in j−i updates satisfies θ−1−L ≤ 2w(j−i).
-/

theorem calibration_counter_product_control (T : ℕ) (z e : ℕ → ℝ)
    (w θ M : ℝ) (hw : 0 < w) (hu : w ≤ 1) (ht : 0 ≤ θ)
    (init : z 0 = 0)
    (hz : ∀ k < T, |z (k+1) - z k| ≤ 1)
    (he : ∀ k < T, |e k| ≤ 1)
    (low : ∀ k < T, z k ≤ 1 → z (k+1) < 0 → w/3 ≤ z (k+1) - z k - e k)
    (high : ∀ k < T, θ ≤ z k → z (k+1) - z k - e k ≤ -w/3)
    (drift : ∀ k < T, z (k+1) - z k - e k ≤ 3*w/2)
    (cap : ∀ i j : ℕ, i ≤ j → j ≤ T → ∀ d : ℝ, |d| = 1 →
      ∏ k ∈ Finset.Ico i j, (1 + w/16 * (d * e k)) ≤ M) :
    let L := Real.log M / (w/16)
    (∀ j ≤ T, -L ≤ z j ∧ z j ≤ θ + 1 + L) ∧
    (∀ i j : ℕ, i ≤ j → j ≤ T → z i ≤ 1 → θ ≤ z j →
      θ - 1 - L ≤ 2*w*((j-i : ℕ) : ℝ)) := by
  intro L
  have err (i j : ℕ) (ij : i ≤ j) (jt : j ≤ T) (d : ℝ) (hd : |d| = 1) :
      d * (∑ k ∈ Finset.Ico i j, e k) ≤ L + 2*(w/16)*((j-i : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    have t := calibration_wealth_interval_bound (Finset.Ico i j) (fun k => d*e k)
      (fun k hk => by
        rw [abs_mul, hd, one_mul]
        exact he k ((Finset.mem_Ico.mp hk).2.trans_le jt))
      (w/16) M (by positivity) (by linarith) (cap i j ij jt d hd)
    rwa [Nat.card_Ico] at t
  let f := fun k => z (k+1) - z k - e k
  have total (i j : ℕ) (ij : i ≤ j) :
      (∑ k ∈ Finset.Ico i j, f k) = z j - z i - ∑ k ∈ Finset.Ico i j, e k := by
    unfold f
    rw [Finset.sum_sub_distrib,Finset.sum_Ico_eq_sub _ ij,Finset.sum_range_sub,
      Finset.sum_range_sub]
    ring
  have startLow (j : ℕ) (jt : j ≤ T) :
      ∃ i ≤ j, 0 ≤ z i ∧ ∀ k ∈ Finset.Ico i j, w/3 ≤ f k := by
    induction j with
    | zero => exact ⟨0, le_rfl, init.ge, by simp⟩
    | succ j ih =>
      by_cases h : z (j+1) < 0
      · obtain ⟨i,ij,b,u⟩ := ih (by omega)
        refine ⟨i,by omega,b,?_⟩
        intro k hk
        rcases (Finset.mem_Ico.mp hk) with ⟨e1,e2⟩
        by_cases eq : k = j
        · subst k
          exact low j (by omega) (by linarith [(abs_le.mp (hz j (by omega))).1]) h
        exact u k (Finset.mem_Ico.mpr ⟨e1,by omega⟩)
      · exact ⟨j+1, le_rfl, le_of_not_gt h, by simp⟩
  have startHigh (j : ℕ) (jt : j ≤ T) :
      ∃ i ≤ j, z i ≤ θ+1 ∧ ∀ k ∈ Finset.Ico i j, θ ≤ z k := by
    induction j with
    | zero => exact ⟨0, le_rfl, by linarith, by simp⟩
    | succ j ih =>
      by_cases h : θ ≤ z j
      · obtain ⟨i,ij,b,u⟩ := ih (by omega)
        refine ⟨i,by omega,b,?_⟩
        intro k hk
        rcases (Finset.mem_Ico.mp hk) with ⟨e1,e2⟩
        by_cases eq : k = j
        · exact eq.symm ▸ h
        exact u k (Finset.mem_Ico.mpr ⟨e1,by omega⟩)
      · refine ⟨j+1, le_rfl, ?_, by simp⟩
        linarith [(abs_le.mp (hz j (by omega))).2]
  constructor
  · intro j jt
    constructor
    · obtain ⟨i,ij,b,u⟩ := startLow j jt
      have t : (∑ _k ∈ Finset.Ico i j, w/3) ≤ ∑ k ∈ Finset.Ico i j, f k :=
        Finset.sum_le_sum u
      rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,total i j ij] at t
      linarith [err i j ij jt (-1) (by norm_num),
        show 0 ≤ w * ((j-i : ℕ) : ℝ) by positivity]
    · obtain ⟨i,ij,b,u⟩ := startHigh j jt
      have t : (∑ k ∈ Finset.Ico i j, f k) ≤ ∑ _k ∈ Finset.Ico i j, -w/3 :=
        Finset.sum_le_sum (fun k hk =>
          high k ((Finset.mem_Ico.mp hk).2.trans_le jt) (u k hk))
      rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,total i j ij] at t
      linarith [err i j ij jt 1 (by norm_num),
        show 0 ≤ w * ((j-i : ℕ) : ℝ) by positivity]
  · intro i j ij jt a b
    have t : (∑ k ∈ Finset.Ico i j, f k) ≤ ∑ _k ∈ Finset.Ico i j, 3*w/2 :=
      Finset.sum_le_sum (fun k hk => drift k ((Finset.mem_Ico.mp hk).2.trans_le jt))
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,total i j ij] at t
    linarith [err i j ij jt 1 (by norm_num),
      show 0 ≤ w * ((j-i : ℕ) : ℝ) by positivity]
