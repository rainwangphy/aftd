import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.PriorBlindContentionFirstFourOrderPlateau
import AFTD.Kb.Tcs.MarginalOnlyContentionFiveWiseAsymptotics
import AFTD.Kb.Tcs.PriorBlindPoissonHighOrderMoments
import AFTD.Kb.Tcs.PriorBlindPoissonHighOrderDual
import AFTD.Kb.Tcs.PriorBlindPoissonHighOrderTrialLaws
import AFTD.Kb.Tcs.PriorBlindExactPoissonMinimax
import AFTD.Kb.Tcs.PriorBlindPoissonLosses
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Hn

/-!
# prior_blind_first_plateau_lattice_splitting_five_or_six

Topic: online_algorithms   Node: bc90aae62205

Provenance: helper lemma. step towards prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting

Let x = √k, f = x − ⌊x⌋, u = min(f, 1−f) and w = u(1−u)/4. For every fixed independence order t with 5 ≤ t ≤ 6, x³ times (1/(2x) minus the shortfall 1 minus the prior-blind uniform contention value), minus the constant A, tends to zero, where A = 11/8 + w for t = 6 and A = 19/32 − u²/4 for u ≤ 1/4, A = 5/8 − w otherwise, for t = 5.
-/

set_option maxHeartbeats 3000000
namespace PBHigh
open Finset Filter Matrix
open scoped Topology Matrix
noncomputable section

private theorem continuous_mark (t : ℕ) : Continuous (mark t) := by
  by_cases h : t = 6
  · unfold mark
    simp only [h,if_true]
    fun_prop
  have id : mark t = fun u => 19/32 - u^2/4 + (max 0 (u-1/4))^2/2 := by
    funext u
    rw [mark,if_neg h]
    by_cases l : u ≤ 1/4
    · rw [if_pos l,max_eq_left (by linarith)]
      ring
    · rw [if_neg l,max_eq_right (by linarith)]
      ring
  rw [id]
  fun_prop

private theorem correction_limit (t : ℕ) (ht : t = 5 ∨ t = 6)
    (L : ℕ → ℝ) (opt : ∀ k, 1 ≤ k → IsLUB (prior_blind_poisson_losses t k) (L k)) :
    Tendsto (fun k => (rad k)^3 * (1/(2*rad k)-L k) - mark t |phase (rad k)|) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro p hp
  have bounded (n : ℕ) : phase (rad (p n)) ∈ Set.Icc (-(1/2:ℝ)) (1/2) :=
    abs_le.mp (phase_abs (Real.sqrt_nonneg _)).2
  obtain ⟨f,hf,q,hq,hf'⟩ := isCompact_Icc.tendsto_subseq bounded
  let k := p ∘ q
  have hk : Tendsto k atTop atTop := hp.comp hq.tendsto_atTop
  have ft : Tendsto (fun n => phase (rad (k n))) atTop (𝓝 f) := hf'
  have hh : |f| ≤ 1/2 := abs_le.mpr hf
  have op : ∀ᶠ n in atTop, IsLUB (prior_blind_poisson_losses t (k n)) (L (k n)) :=
    (hk.eventually (eventually_ge_atTop 1)).mono fun _ h => opt _ h
  refine ⟨q,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro ε hε
    have dt : Tendsto (fun n => -30000/rad (k n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (rad_infty hk)
    filter_upwards [op,(rad_infty hk).eventually (eventually_ge_atTop 160),
      dt.eventually (lt_mem_nhds hε)] with n H hx E
    change ε < (rad (k n))^3*(1/(2*rad (k n))-L (k n))-mark t |phase (rad (k n))|
    rw [neg_div] at E
    linarith only [E,prior_blind_poisson_high_order_dual t (k n) ht _ hx (rad_sq _) _ H]
  · intro ε hε
    obtain ⟨z,c,hyε,hz,H⟩ := prior_blind_poisson_high_order_trial_laws t ht L k hk f ft hh op ε hε
    have mt : Tendsto (fun n => mark t |phase (rad (k n))|) atTop (𝓝 (mark t |f|)) :=
      ((continuous_mark t).tendsto _).comp ft.abs
    filter_upwards [H,(hz.sub mt).eventually (gt_mem_nhds hyε)] with n Hn E
    exact lt_of_le_of_lt (sub_le_sub_right Hn _) E

end
end PBHigh

/-- Second-order lattice-splitting expansion of the contention shortfall for orders 5 and 6. -/
theorem prior_blind_first_plateau_lattice_splitting_five_or_six (t : ℕ) (h5 : 5 ≤ t) (h6 : t ≤ 6) :
    Filter.Tendsto (fun k : ℕ =>
      let x := Real.sqrt k
      let f := x - (⌊x⌋₊ : ℝ)
      let u := min f (1 - f)
      let w := u * (1 - u) / 4
      x ^ 3 * (1 / (2 * x) - (1 - prior_blind_uniform_contention_value t k))
        - (if t = 6 then 11 / 8 + w else if u ≤ 1 / 4 then 19 / 32 - u ^ 2 / 4 else 5 / 8 - w))
      Filter.atTop (nhds (0 : ℝ)) := by
  have ht : t = 5 ∨ t = 6 := by omega
  have h := PBHigh.correction_limit t ht (fun k => 1-prior_blind_uniform_contention_value t k)
    (fun k hk => prior_blind_exact_poisson_minimax t k (by omega) hk)
  apply h.congr
  intro k
  unfold PBHigh.rad
  rw [(PBHigh.phase_abs (Real.sqrt_nonneg _)).1]
  rfl
