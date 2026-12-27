import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousAnalyticCone

/-!
# condorcet_oblivious_common_lags

Topic: social_choice   Node: 9decdc29e15e

Provenance: helper lemma. IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates the separate question on fixed sampling recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/weights.md and experiments 83761–63, 83765. For background on binary renewal correlations see https://arxiv.org/abs/2108.11293. For a related scalar positivity argument see https://www.math.ru.nl/~mueger/CA-notes.pdf#page=146. This step concerns restricted rules and auxiliary sequences.

Let I be a nonempty topological space. Take b≥0 and δ>0 real. Let f from the reals to the bounded continuous real functions on I be analytic at every point of [0,b] with f(0)=0. For all natural n the derivative of order n+1 at zero is (n+1)! times a given bounded continuous function g_n. If f(b)(x)≤−δ for all x in I then there exist a finite set s of natural numbers, nonnegative real weights w_i defined on all natural numbers and summing to one over s, and η>0, with the weighted sum of g_i(x) over s at most −η for every x.
-/

open Finset Filter
open scoped Topology NNReal BoundedContinuousFunction
set_option maxHeartbeats 4800000

theorem condorcet_oblivious_common_lags
    {I : Type} [TopologicalSpace I] [Nonempty I]
    (b δ : ℝ) (hb : 0 ≤ b) (hd : 0 < δ)
    (f : ℝ → (I →ᵇ ℝ)) (hf : AnalyticOnNhd ℝ f (Set.Icc 0 b)) (h0 : f 0 = 0)
    (g : ℕ → I →ᵇ ℝ)
    (coeff : ∀ n : ℕ, iteratedDeriv (n+1) f 0 = ((n+1).factorial:ℝ) • g n)
    (neg : ∀ x, f b x ≤ -δ) :
    ∃ (s : Finset ℕ) (w : ℕ → ℝ) (η : ℝ), 0 < η ∧ (∀ i, 0 ≤ w i) ∧
      (∑ i ∈ s, w i = 1) ∧ ∀ x, (∑ i ∈ s, w i * g i x) ≤ -η := by
  classical
  let V := Submodule.span ℝ≥0 (Set.range g)
  have inc (n : ℕ) : iteratedDeriv n f 0 ∈ V.topologicalClosure := by
    apply V.le_topologicalClosure
    cases n with
    | zero => rw [iteratedDeriv_zero, h0]; exact V.zero_mem
    | succ n =>
      rw [coeff]
      let c : ℝ≥0 := ⟨((n+1).factorial:ℝ),by positivity⟩
      exact V.smul_mem c (Submodule.subset_span (Set.mem_range_self n))
  have con : f b ∈ closure (V : Set (I →ᵇ ℝ)) :=
    condorcet_oblivious_analytic_cone V.topologicalClosure
      V.isClosed_topologicalClosure 0 b hb f hf inc
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp con (δ/2) (by positivity)
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (show y ∈ Submodule.span ℝ≥0 (Set.range g) from hy)
  have yn (x : I) : y x ≤ -(δ/2) := by
    have bd : dist (f b x) (y x) < δ/2 :=
      (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt d
    rw [Real.dist_eq, abs_lt] at bd
    linarith only [neg x,bd.1]
  have row (x : I) : (∑ i ∈ c.support, (c i:ℝ)*g i x) = y x := by
    have a := congrArg (BoundedContinuousFunction.evalCLM ℝ x) hc
    simpa only [Finsupp.sum, map_sum, NNReal.smul_def, map_smul,
      BoundedContinuousFunction.evalCLM_apply, smul_eq_mul] using a
  have non : c.support.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    let x := Classical.arbitrary I
    have hx := row x
    rw [he,sum_empty] at hx
    linarith only [hx,yn x,hd]
  let T := ∑ i ∈ c.support, (c i:ℝ)
  have tp : 0 < T := sum_pos (fun i hi =>
    NNReal.coe_pos.mpr (pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))) non
  refine ⟨c.support,fun i => (c i:ℝ)/T,(δ/2)/T,by positivity,
    fun i => div_nonneg (c i).coe_nonneg tp.le,?_,?_⟩
  · rw [← sum_div]
    exact div_self tp.ne'
  · intro x
    simp only [div_mul_eq_mul_div,← sum_div,row,← neg_div]
    exact div_le_div_of_nonneg_right (by linarith only [yn x]) tp.le
