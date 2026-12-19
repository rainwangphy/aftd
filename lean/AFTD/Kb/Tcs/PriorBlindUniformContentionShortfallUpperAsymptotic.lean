import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindContentionMarkedFamilyUpper
import AFTD.Kb.Tcs.PriorBlindContentionMarkedCountUpper
import AFTD.Kb.Tcs.FiniteQuadratureAbsoluteMomentExtremality
import AFTD.Kb.Tcs.PriorBlindPoissonStandardizedMomentTargets
import AFTD.Kb.Tcs.EvenNormalQuadratureSingleMomentDefect
import AFTD.Kb.Tcs.PriorBlindExactPoissonMinimax
import AFTD.Kb.Tcs.ApproximateEvenMomentsQuadratureAbsoluteBound
import AFTD.Kb.Tcs.EvenNormalQuadraturePositivePartStrictAntitone
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.EvenNormalQuadraturePositivePart
import AFTD.Kb.Tcs.PriorBlindPoissonLosses
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# prior_blind_uniform_contention_shortfall_upper_asymptotic

Topic: online_algorithms   Node: 14f6ff6aa605

Provenance: helper lemma. step towards prior_blind_uniform_contention_four_order_plateaus

For fixed t at least 3 and every ε > 0, eventually in the capacity k the shortfall sqrt(k) times one minus the prior-blind uniform contention value at (t,k) is at most the order-2 floor((t+1)/4) positive-part normal quadrature value plus ε.
-/

open Finset Filter Polynomial
open scoped Topology
set_option maxHeartbeats 2400000

namespace PB2292
theorem scaled_le (k a : ℕ) (hk : 1 ≤ k) :
    let s := Real.sqrt (k:ℝ)
    let z := ((a:ℝ)-k)/s
    s * (max 0 ((a:ℝ)+1-k)/((a:ℝ)+1)) ≤ (|z|+z)/2+s⁻¹ := by
  intro s z
  have hp : 0 < s := by unfold s; positivity
  have sq : s^2 = k := Real.sq_sqrt (by positivity)
  have ha : 0 < (a:ℝ)+1 := by positivity
  by_cases l : (a:ℝ)+1 ≤ k
  · rw [max_eq_left (sub_nonpos.mpr l),zero_div,mul_zero]
    linarith [neg_le_abs z,inv_pos.mpr hp]
  have h : 0 ≤ (a:ℝ)+1-k := by linarith
  rw [max_eq_right h]
  calc
    _ ≤ s*(((a:ℝ)+1-k)/k) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left h (by positivity) (by linarith)) hp.le
    _ = z+s⁻¹ := by unfold z; rw [← sq]; field_simp; ring
    _ ≤ _ := by linarith [le_abs_self z]

theorem abs_lim (r : ℕ) (hr : 1 ≤ r) (n : ℕ → ℕ) (w z : (k : ℕ) → Fin (n k) → ℝ)
    (hw : ∀ k i, 0 ≤ w k i)
    (hm : ∀ d < 2*r, Tendsto (fun k => ∑ i, w k i * z k i ^ (2*d)) atTop
      (𝓝 (in1545_mom (2*d)))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (∑ i, w k i * |z k i|) < 2 * even_normal_quadrature_positive_part r + ε := by
  classical
  obtain ⟨card,_,rule⟩ := in1545_pos_rule (2*r) (by omega) ⟨r,by ring⟩
  let H := (hermite (2*r)).map (Int.castRingHom ℝ)
  let R := H.roots.toFinset.filter (fun z => 0 < z)
  let W (z : ℝ) := ((2*r).factorial:ℝ) / ((derivative H).eval z)^2
  have c : R.card = r := by change 2 * R.card = _ at card; omega
  obtain ⟨a,s,ls⟩ : ∃ a s, R.toList = a::s := by
    cases hl : R.toList with
    | nil => have := congrArg List.length hl; simp [c] at this; omega
    | cons a s => exact ⟨_,_,rfl⟩
  have len : s.length+1 = r := by simpa [c] using (congrArg List.length ls).symm
  have pos (x) (hx : x ∈ a::s) : 0 < x := by
    rw [← ls,mem_toList] at hx
    exact (mem_filter.mp hx).2
  refine approximate_even_moments_quadrature_absolute_bound a (pos a (by simp)) s
    (fun x hx => pos x (by simp [hx])) (fun i : R => (i:ℝ)) (fun i => 2*W i)
    (fun i => by rw [← ls,mem_toList]; exact i.property) n w z hw ?_ _ ?_
  · intro d hd
    rw [len] at hd
    have ex := rule (X^d) (by rw [natDegree_X_pow]; exact hd)
    rw [pow_comp,X_comp,← pow_mul,mon] at ex
    simp only [eval_pow,eval_X] at ex
    simp only [mul_assoc,← mul_sum]
    rw [sum_coe_sort R (fun x => W x * (x^2)^d)]
    change Tendsto _ _ (𝓝 (2 * ∑ x ∈ R, W x * (x^2)^d))
    rw [← ex]
    simpa only [pow_mul] using hm d hd
  · simp only [mul_assoc,← mul_sum]
    rw [sum_coe_sort R (fun x => W x * x),in1545_enq_eq]
    exact lt_add_of_pos_right _ hε
end PB2292

/-- Sharp upper half of the shortfall asymptotic: the shortfall is eventually at most the Chebyshev–Markov–Krein value `even_normal_quadrature_positive_part ((t+1)/4)` plus ε. -/
theorem prior_blind_uniform_contention_shortfall_upper_asymptotic
    (t : ℕ) (ht : 3 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop,
      Real.sqrt (k : ℝ) * (1 - prior_blind_uniform_contention_value t k) ≤
        even_normal_quadrature_positive_part ((t + 1) / 4) + ε := by
  classical
  let r := (t+1)/4
  have hr : 1 ≤ r := by unfold r; omega
  let K (k : ℕ) := max 1 k
  let s (k : ℕ) := Real.sqrt (K k:ℝ)
  have kp (k : ℕ) : 1 ≤ K k := le_max_left _ _
  have sp (k : ℕ) : 0 < s k := by have := kp k; unfold s; positivity
  let L k := 1 - prior_blind_uniform_contention_value t (K k)
  have approx (k : ℕ) : ∃ (n : ℕ) (a : Fin n → ℕ) (w : Fin n → ℝ), (∀ i, 0 < w i) ∧
      (∀ j : Fin t, ∑ i, w i * ((a i).choose j.val:ℝ) = (K k:ℝ)^j.val/j.val.factorial) ∧
      s k * L k < s k * (∑ i,w i*(max 0 ((a i:ℝ)+1-K k)/((a i:ℝ)+1)))+ε/4 := by
    have lub := prior_blind_exact_poisson_minimax t (K k) (by omega) (kp k)
    obtain ⟨v,⟨n,a,w,p,m,rfl⟩,h,_⟩ := lub.exists_between_sub_self
      (div_pos (show 0 < ε/4 by positivity) (sp k))
    refine ⟨n,a,w,p,m,?_⟩
    have B := (lt_div_iff₀ (sp k)).mp (sub_lt_comm.mp h)
    unfold L
    linarith only [B]
  choose n a w pos mom near using approx
  let z (k : ℕ) (i : Fin (n k)) := ((a k i:ℝ)-K k)/s k
  obtain ⟨M,lim,iffM⟩ := prior_blind_poisson_standardized_moment_targets
  have hK : Tendsto K atTop atTop := tendsto_atTop_mono (fun k => le_max_right 1 k) tendsto_id
  have hm (d) (hd : d < 2*r) : Tendsto (fun k => ∑ i, w k i * z k i ^ (2*d)) atTop
      (𝓝 (in1545_mom (2*d))) := by
    apply ((lim (2*d)).comp hK).congr
    intro k
    exact ((iffM t (K k) (by omega) (kp k) (a k) (w k)).mp (mom k)
      ⟨2*d,by unfold r at hd; omega⟩).symm
  have ha := PB2292.abs_lim r hr n w z (fun k i => (pos k i).le) hm ε hε
  have si : Tendsto (fun k => (s k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hK))
  filter_upwards [ha,si.eventually (Iio_mem_nhds (by positivity : 0 < ε/4)),eventually_ge_atTop 1]
    with k h small hk
  have mass : ∑ i, w k i = 1 := by simpa using mom k ⟨0,by omega⟩
  have mean : ∑ i, w k i*z k i = 0 := by
    have m : ∑ i,w k i*(a k i:ℝ) = (K k:ℝ) := by simpa using mom k ⟨1,by omega⟩
    simp only [z,← mul_div_assoc,← sum_div,mul_sub,sum_sub_distrib,← sum_mul,m,mass,
      one_mul,sub_self,zero_div]
  have bound : s k * (∑ i,w k i*(max 0 ((a k i:ℝ)+1-K k)/((a k i:ℝ)+1))) ≤
      (∑ i,w k i*|z k i|)/2+(s k)⁻¹ := by
    rw [mul_sum]
    calc
      _ ≤ ∑ i,w k i*((|z k i|+z k i)/2+(s k)⁻¹) := by
        refine sum_le_sum fun i _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (PB2292.scaled_le _ _ (kp k)) (pos k i).le
      _ = _ := by
        simp only [mul_add,← mul_div_assoc,sum_add_distrib,← sum_div,← sum_mul,mass,mean,
          one_mul,add_zero]
  have fin : s k * L k ≤ even_normal_quadrature_positive_part r + ε := by
    change (s k)⁻¹ < ε/4 at small
    linarith only [bound,near k,h,small]
  simpa only [K,s,L,max_eq_right hk,r] using fin
