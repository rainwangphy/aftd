import AFTD.Prelude

/-!
# condorcet_oblivious_analytic_cone

Topic: social_choice   Node: eb80189f4a8c

Provenance: helper lemma. IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates the separate question on fixed sampling recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/weights.md and experiments 83761–63, 83765. For background on binary renewal correlations see https://arxiv.org/abs/2108.11293. For a related scalar positivity argument see https://www.math.ru.nl/~mueger/CA-notes.pdf#page=146. This step concerns restricted rules and auxiliary sequences.

For a real Banach space E let K be a closed submodule over the nonnegative reals. Given real a≤b and f from the reals to E analytic at each point of the closed interval [a,b], if all iterated derivatives of f at a, including order zero, are in K then f(b) belongs to K.
-/

open Finset Filter
open scoped Topology NNReal BoundedContinuousFunction
set_option maxHeartbeats 4800000

theorem condorcet_oblivious_analytic_cone
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : Submodule ℝ≥0 E) (closed : IsClosed (K : Set E))
    (a b : ℝ) (ab : a ≤ b) (f : ℝ → E) (hf : AnalyticOnNhd ℝ f (Set.Icc a b))
    (h : ∀ n : ℕ, iteratedDeriv n f a ∈ K) :
    f b ∈ K := by
  let S := ⋂ n : ℕ, (iteratedDeriv n f) ⁻¹' (K : Set E)
  have mem (x : ℝ) : x ∈ S ↔ ∀ n : ℕ, iteratedDeriv n f x ∈ K :=
    Set.mem_iInter
  have cl : IsClosed (S ∩ Set.Icc a b) := by
    unfold S
    rw [Set.inter_comm, Set.inter_iInter]
    refine isClosed_iInter fun n => ?_
    rw [iteratedDeriv_eq_iterate]
    exact (hf.iterated_deriv n).continuousOn.preimage_isClosed_of_isClosed
      isClosed_Icc closed
  have prop : Set.Icc a b ⊆ S := by
    apply cl.Icc_subset_of_forall_mem_nhdsWithin ((mem a).mpr h)
    intro x hx
    obtain ⟨p,r,hp⟩ := hf x ⟨hx.2.1, hx.2.2.le⟩
    have powers (n : ℕ) : ∃ q : FormalMultilinearSeries ℝ ℝ E, HasFPowerSeriesOnBall (iteratedDeriv n f) q x r := by
      induction n with
      | zero => rw [iteratedDeriv_zero]; exact ⟨p,hp⟩
      | succ n ih =>
        obtain ⟨q,hq⟩ := ih
        rw [iteratedDeriv_succ]
        exact ⟨_,(ContinuousLinearMap.apply ℝ E (1 : ℝ)).comp_hasFPowerSeriesOnBall hq.fderiv⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.eball_mem_nhds x hp.r_pos)] with y hxy hy
    apply (mem y).mpr
    intro n
    obtain ⟨q,hq⟩ := powers n
    have sub : y-x ∈ Metric.eball (0:ℝ) r := by
      simpa only [Metric.mem_eball,edist_eq_enorm_sub,sub_zero] using hy
    have sum := hq.hasSum_iteratedFDeriv sub
    rw [add_sub_cancel] at sum
    apply closed.mem_of_tendsto sum
    filter_upwards with s
    apply K.sum_mem
    intro j _
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,prod_const,card_univ,
      Fintype.card_fin,smul_smul]
    have kth : iteratedDeriv j (iteratedDeriv n f) x ∈ K := by
      simpa only [iteratedDeriv_eq_iterate, Function.iterate_add_apply] using
        (mem x).mp hx.1 (j+n)
    have h0 : 0 ≤ y-x := sub_nonneg.mpr (le_of_lt hxy)
    let c : ℝ≥0 := ⟨(j.factorial:ℝ)⁻¹ * (y-x)^j,by positivity⟩
    exact K.smul_mem c kth
  simpa only [iteratedDeriv_zero] using
    (mem b).mp (prop (Set.right_mem_Icc.mpr ab)) 0
