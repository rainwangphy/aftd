import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousRenewalMixture
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousVectorSeries
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousRenewalIdentity

/-!
# condorcet_oblivious_weighted_reset

Topic: social_choice   Node: 233fb3859621

Provenance: helper lemma. IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates the separate question on fixed sampling recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/weights.md and experiments 83761–63, 83765. For background on binary renewal correlations see https://arxiv.org/abs/2108.11293. For a related scalar positivity argument see https://www.math.ru.nl/~mueger/CA-notes.pdf#page=146. This step concerns restricted rules and auxiliary sequences.

Take a nonempty topological space I, reals 0<h<1, R>1/h, C, and sequences p_n,q_n of bounded continuous real functions on I. Assume p_0=h, q_0=0 as constant functions, every p_n is pointwise in [0,h], ‖p_n‖ R^n≤C and ‖q_n‖≤1 for all n. Write c_n for the sum of q_i p_(n−i) from i zero through n. Suppose q_(n+1)+c_n−c_(n+1)=(1−h)(p_(n+1)−h p_n) for all natural n. Then there exist a finite set s of natural numbers, nonnegative weights w on the natural numbers summing to one over s and η>0 such that the sum over i in s of w_i q_(i+1)(x) is at most −η at every x in I.
-/

open Finset Filter
open scoped Topology NNReal BoundedContinuousFunction
set_option maxHeartbeats 4800000

theorem condorcet_oblivious_weighted_reset
    {I : Type} [TopologicalSpace I] [Nonempty I]
    (h R C : ℝ) (hp : 0 < h) (hl : h < 1) (hr : 1/h < R)
    (p q : ℕ → I →ᵇ ℝ)
    (p0 : p 0 = h • (1 : I →ᵇ ℝ)) (q0 : q 0 = 0)
    (bound : ∀ n x, 0 ≤ p n x ∧ p n x ≤ h)
    (decay : ∀ n, ‖p n‖ * R^n ≤ C) (qb : ∀ n, ‖q n‖ ≤ 1)
    (hrec : ∀ n : ℕ, q (n+1) + (∑ i ∈ range (n+1), q i * p (n-i)) -
      (∑ i ∈ range (n+2), q i * p (n+1-i)) = (1-h) • (p (n+1)-h • p n)) :
    ∃ (s : Finset ℕ) (w : ℕ → ℝ) (η : ℝ), 0 < η ∧ (∀ i, 0 ≤ w i) ∧
      (∑ i ∈ s, w i = 1) ∧ ∀ x, (∑ i ∈ s, w i * q (i+1) x) ≤ -η := by
  let P (z : ℝ) := ∑' n : ℕ, z^n • p n
  let Q (z : ℝ) := ∑' n : ℕ, z^n • q n
  have rp : 0 < R := (one_div_pos.mpr hp).trans hr
  obtain ⟨pa,ps,_⟩ := condorcet_oblivious_vector_series p R C rp decay
  obtain ⟨_,qs,qd⟩ := condorcet_oblivious_vector_series q 1 1 zero_lt_one
    (by simpa using qb)
  have ball (z : ℝ) (hz : z ∈ Set.Icc 0 (1/h)) : z ∈ Metric.ball (0:ℝ) R := by
    rw [Metric.mem_ball,Real.dist_eq, sub_zero, abs_of_nonneg hz.1]
    exact hz.2.trans_lt hr
  refine condorcet_oblivious_renewal_mixture h hp hl P Q (fun n => q (n+1))
    (fun z hz => pa z (ball z hz)) ?_ ?_ ?_ (fun n => qd (n+1))
  · intro z hz x
    have z0 := hz.1
    have eval : HasSum (fun n : ℕ => z^n * p n x) (P z x) :=
      ((ps z (ball z hz)).of_norm.hasSum).mapL (BoundedContinuousFunction.evalCLM ℝ x)
    rcases lt_or_ge z 1 with l|l
    · have top := (hasSum_geometric_of_lt_one z0 l).mul_right h
      have h1 : P z x ≤ (1-z)⁻¹*h := hasSum_le (fun n =>
        mul_le_mul_of_nonneg_left (bound n x).2 (pow_nonneg z0 n)) eval top
      have u := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr l.le)
      rw [← mul_assoc,mul_inv_cancel₀ (sub_pos.mpr l).ne',one_mul] at u
      linarith
    · have pos : 0 ≤ P z x := by
        rw [← eval.tsum_eq]
        exact tsum_nonneg (fun n => mul_nonneg (pow_nonneg z0 n) (bound n x).1)
      linarith only [hp,mul_nonneg (sub_nonneg.mpr l) pos]
  · have eq : Q 0 = (0:ℝ)^0 • q 0 := by
      unfold Q
      exact tsum_eq_single 0 (fun n hn => by rw [zero_pow hn,zero_smul])
    simp [eq,q0]
  · filter_upwards [Metric.ball_mem_nhds (0:ℝ) rp,
      Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with z zp zq
    exact condorcet_oblivious_renewal_identity h z p q p0 q0 (ps z zp) (qs z zq) hrec
