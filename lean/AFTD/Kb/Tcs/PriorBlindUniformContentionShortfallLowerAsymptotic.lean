import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindContentionConditionalCountCertificate
import AFTD.Kb.Tcs.FiniteQuadratureAbsoluteMomentExtremality
import AFTD.Kb.Tcs.EvenNormalQuadraturePositivePartStrictAntitone
import AFTD.Kb.Tcs.EvenNormalQuadratureSingleMomentDefect
import AFTD.Kb.Tcs.PriorBlindPoissonAsymptoticLatticeCorrection
import AFTD.Kb.Tcs.EvenNormalQuadraturePositivePart
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue

/-!
# prior_blind_uniform_contention_shortfall_lower_asymptotic

Topic: online_algorithms   Node: 3ad10796f0a1

Provenance: helper lemma. step towards prior_blind_uniform_contention_four_order_plateaus

For fixed t at least 3 and every ε > 0, eventually in the capacity k the order-2 floor((t+1)/4) positive-part normal quadrature value minus ε is at most the shortfall sqrt(k) times one minus the prior-blind uniform contention value at (t,k).
-/

open Filter Finset PB2292
open scoped Topology
set_option maxHeartbeats 1800000

/-- Sharp lower half of the shortfall asymptotic: the shortfall is eventually at least the quadrature value minus ε. -/
theorem prior_blind_uniform_contention_shortfall_lower_asymptotic
    (t : ℕ) (ht : 3 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop,
      even_normal_quadrature_positive_part ((t + 1) / 4) - ε ≤
        Real.sqrt (k : ℝ) * (1 - prior_blind_uniform_contention_value t k) := by
  classical
  let r := (t+1)/4
  have hr : 1 ≤ r := by unfold r; omega
  let q := even_normal_quadrature_positive_part r
  obtain ⟨R,W,D,wp,dp,hq,exactness⟩ := even_normal_quadrature_single_moment_defect r hr
  let c := 1-ε/(1+|q|+ε)
  have cp : 0 < c := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [abs_nonneg q]))
  have cs : c < 1 := sub_lt_self _ (by positivity)
  have cq : q - ε < c*q := by
    have h : ε/(1+|q|+ε)*q < ε := by
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (by linarith [le_abs_self q]) hε
    unfold c
    linarith
  let a (k) : R ⊕ Bool → ℕ := Sum.elim (fun i => grid i.val k) (edge k)
  let w (k) : R ⊕ Bool → ℝ := Sum.elim (fun i => W i.val) (fun _ => ew r D k)
  have hw (k i) : 0 ≤ w k i := by
    cases i with
    | inl i => exact (wp i.val i.property).le
    | inr i => change 0 ≤ ew r D k; unfold ew rad; positivity
  have hm (j : Fin t) : Tendsto (fun k => ∑ i,w k i * std k (a k i)^j.val) atTop (𝓝 (in1545_mom j.val)) := by
    have hj : j.val ≤ 4*r+1 := by unfold r; omega
    have low : Tendsto (fun k => ∑ i : R,W i.val * std k (grid i.val k)^j.val)
        atTop (𝓝 (∑ i : R,W i.val * i.val^j.val)) :=
      tendsto_finsetSum _ (fun i _ => ((nearby i.val).pow _).const_mul _)
    rw [sum_coe_sort R (fun z => W z * z^j.val)] at low
    rw [← exactness _ hj]
    simp only [Fintype.sum_sum_type,w,a,Sum.elim_inl,Sum.elim_inr]
    exact low.add (edge_lim r D j.val hj)
  have close : Tendsto (fun k => ∑ i : R,W i.val * fee k (grid i.val k)) atTop (𝓝 q) := by
    unfold q
    rw [← hq,← sum_coe_sort R (fun z => W z * max 0 z)]
    exact tendsto_finsetSum _ (fun i _ => (reward i.val).const_mul _)
  have lower := prior_blind_poisson_asymptotic_lattice_correction t (by omega) a w hw hm c cp cs
  filter_upwards [lower,(close.const_mul c).eventually (Ioi_mem_nhds cq)] with k hk lk
  refine le_trans ?_ hk
  change q - ε ≤ c * ∑ i,w k i * fee k (a k i)
  change q - ε < c * ∑ i : R,W i.val * fee k (grid i.val k) at lk
  simp only [Fintype.sum_sum_type,w,a,Sum.elim_inl,Sum.elim_inr]
  refine lk.le.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) cp.le)
  exact sum_nonneg fun _ _ => by unfold ew fee rad; positivity
