import AFTD.Prelude
import AFTD.Kb.Physics.CczFlowerRandomizedNegativity
import AFTD.Kb.Physics.CczFlowerNegativitySandwich

/-!
# op_2949_ccz_flower_scaling_limit_negativity

Topic: quantum_mechanics   Node: 228b779dc220

Provenance: original. Related work: Scaling question proposed in OP-2949 at AFTD, motivated by the flower states of arXiv:2506.20075 Section VIII. Equation (28) there concerns the overlap used in a witness. Here the quantity is the central-cut partial-transpose negativity for gate success probability 1−λ/m.

For every fixed scaling parameter λ ≥ 0, the central-cut bipartite negativity N_m(1 - λ/m) of the randomized CCZ flower state on m petals converges to exp(-λ/2)/2 as m → ∞.
-/

open Filter Topology
set_option maxHeartbeats 1800000

/-- Open Problem OP-2949 (partial): Scaling limit of central-cut negativity with gate failure rate λ/m. -/
theorem op_2949_ccz_flower_scaling_limit_negativity
    (lam : ℝ) (hlam : 0 ≤ lam) :
    Filter.Tendsto
      (fun m : ℕ => ccz_flower_randomized_negativity m (1 - lam / (m : ℝ)))
      Filter.atTop (nhds (Real.exp (-lam / 2) / 2)) := by
  let p (m : ℕ) := 1-lam/(m:ℝ)
  have err : Tendsto (fun m : ℕ => lam/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hp : Tendsto p atTop (𝓝 1) := by
    simpa [p] using (tendsto_const_nhds (x:=(1:ℝ))).sub err
  have ev : ∀ᶠ m in atTop, 1/2 ≤ p m ∧ p m ≤ 1 := by
    filter_upwards [hp.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with m h
    exact ⟨h,sub_le_self _ (div_nonneg hlam (by positivity))⟩
  let a (m : ℕ) := (1-p m+p m^2)^m
  have ha : Tendsto a atTop (𝓝 (Real.exp (-lam))) := by
    have g : Tendsto (fun m : ℕ => (m:ℝ) * (p m^2-p m)) atTop (𝓝 (-lam)) := by
      have q : Tendsto (fun m => -lam * p m) atTop (𝓝 (-lam)) := by
        simpa using hp.const_mul (-lam)
      refine q.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
      have nz : (m:ℝ) ≠ 0 := by positivity
      dsimp [p];field_simp;ring
    apply (Real.tendsto_one_add_pow_exp_of_tendsto g).congr
    intro m
    dsimp [a]
    congr 1
    ring
  have root : Tendsto (fun m => Real.sqrt (a m) / 2) atTop (𝓝 (Real.exp (-lam/2) / 2)) := by
    have e : Real.sqrt (Real.exp (-lam)) = Real.exp (-lam/2) := by
      rw [show -lam = -lam/2 + -lam/2 by ring,Real.exp_add,←sq,Real.sqrt_sq (Real.exp_pos _).le]
      congr 1
      ring
    rw [← e]
    exact ha.sqrt.div_const _
  have zero (u : ℕ → ℝ) (hu : ∀ᶠ m in atTop, 0 ≤ u m ∧ u m ≤ 3/4) :
      Tendsto (fun m => (u m)^m) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)) ?_ ?_
    · filter_upwards [hu] with m h using pow_nonneg h.1 _
    filter_upwards [hu] with m h using pow_le_pow_left₀ h.1 h.2 _
  have hb := zero (fun m => 1-p m/2) (by filter_upwards [ev] with m h;constructor <;> linarith)
  have hc := zero (fun m => 1-3*p m/4) (by filter_upwards [ev] with m h;constructor <;> linarith)
  have low := (root.sub ((hb.pow 2).div (ha.const_mul 4) (by positivity))).sub (hc.div_const 4)
  simp only [zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low root ?_ ?_
  · filter_upwards [ev] with m h using
      (ccz_flower_negativity_sandwich m (p m) (by linarith [h.1]) h.2).1
  filter_upwards [ev] with m h using
    (ccz_flower_negativity_sandwich m (p m) (by linarith [h.1]) h.2).2
