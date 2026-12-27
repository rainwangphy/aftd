import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# condorcet_oblivious_vector_series

Topic: social_choice   Node: 21fa3210ac1d

Provenance: helper lemma. IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates the separate question on fixed sampling recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/weights.md and experiments 83761–63, 83765. For background on binary renewal correlations see https://arxiv.org/abs/2108.11293. For a related scalar positivity argument see https://www.math.ru.nl/~mueger/CA-notes.pdf#page=146. This step concerns restricted rules and auxiliary sequences.

For a sequence p_n in a real Banach space assume positive R and real C satisfy ‖p_n‖ R^n ≤ C for all natural n. The sum of the series x^n p_n is analytic at each real x with |x|<R, the series is absolutely summable there, and its nth derivative at zero is n! times p_n.
-/

open Finset Filter
open scoped Topology NNReal BoundedContinuousFunction
set_option maxHeartbeats 4800000

theorem condorcet_oblivious_vector_series
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℕ → E) (R C : ℝ) (hp : 0 < R) (bound : ∀ n, ‖p n‖ * R^n ≤ C) :
    let f : ℝ → E := fun x => ∑' n : ℕ, x^n • p n
    AnalyticOnNhd ℝ f (Metric.ball 0 R) ∧
      (∀ x ∈ Metric.ball (0:ℝ) R, Summable (fun n : ℕ => ‖x^n • p n‖)) ∧
      (∀ n : ℕ, iteratedDeriv n f 0 = (n.factorial : ℝ) • p n) := by
  intro f
  let q : FormalMultilinearSeries ℝ ℝ E :=
    fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (p n)
  let r : ℝ≥0 := ⟨R,hp.le⟩
  have big : (r : ENNReal) ≤ q.radius := q.le_radius_of_bound C (fun n => by
    simp only [q, ContinuousMultilinearMap.norm_mkPiRing]
    exact bound n)
  have ball : Metric.ball (0:ℝ) R ⊆ Metric.eball 0 q.radius := by
    change Metric.ball (0:ℝ) (r:ℝ) ⊆ _
    rw [← Metric.eball_coe]
    exact Metric.eball_subset_eball big
  have power := q.hasFPowerSeriesOnBall ((ENNReal.coe_pos.mpr
    (show 0 < r from hp)).trans_le big)
  have eq (x : ℝ) (n : ℕ) : q n (fun _ => x) = x^n • p n := by
    simp [q,ContinuousMultilinearMap.mkPiRing_apply]
  have same : f = q.sum := by
    funext x
    simp only [f,FormalMultilinearSeries.sum,eq]
  rw [same]
  refine ⟨fun x hx => power.analyticAt_of_mem (ball hx),?_,?_⟩
  · intro x hx
    simpa only [eq] using q.summable_norm_apply (ball hx)
  · intro n
    rw [iteratedDeriv_eq_iteratedFDeriv,← power.factorial_smul,eq,one_pow,one_smul,
      Nat.cast_smul_eq_nsmul]
