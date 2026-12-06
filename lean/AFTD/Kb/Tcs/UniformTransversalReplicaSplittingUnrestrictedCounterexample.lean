import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalWeightSupportFormula
import AFTD.Kb.Tcs.SupportCoverMinimalIffSingleErasures
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.C

/-!
# uniform_transversal_replica_splitting_unrestricted_counterexample

Topic: combinatorics   Node: c81977c2ad19

Provenance: original. Related work: ArXiv:2612.00371v1, Conjecture 8.2; experiment 52983 examines an unrestricted intermediate replica-splitting principle.

For the explicit support-class families rows oldSupport oldCounts and rows newSupport newCounts, the minimal-transversal weight at normalization 8 is respectively 33/128 and 531/2048, and the first weight is strictly smaller than the second. In the first family, the row with index 5 has exactly 12 colors. Thus this example is outside the short-query assumptions and does not refute the source conjecture.
-/

open Finset
open scoped Classical
namespace ReplicaCounterexample

def oldSupport : Fin 9 → Finset (Fin 6) :=
  ![{0,5},{0,3},{0},{1,3},{1,4,5},{1,5},{2,4},{2,5},{2}]
def oldCounts : Fin 9 → ℕ := ![4,2,2,4,2,2,2,4,2]
def newSupport : Fin 12 → Finset (Fin 7) :=
  ![{0,6},{0,4},{0},{1,6},{1,4},{1},{2,4},{2,5,6},{2,6},{3,5},{3,6},{3}]
def newCounts : Fin 12 → ℕ := ![2,1,5,2,1,5,4,2,2,2,4,2]

def rows {m k : ℕ} (supp : Fin k → Finset (Fin m)) (cnt : Fin k → ℕ) :
    Finset (Finset (Fin k × Fin 8)) :=
  univ.image (fun j => (univ : Finset (Fin k × Fin 8)).filter
    (fun c => c.2.val < cnt c.1 ∧ j ∈ supp c.1))

def qweight {m k : ℕ} (supp : Fin k → Finset (Fin m)) (cnt : Fin k → ℕ) : ℚ :=
  ∑ T ∈ (univ : Finset (Finset (Fin k))).filter
    (fun T => (∀ j ∈ (univ : Finset (Fin m)), ∃ i ∈ T, j ∈ supp i) ∧
      ∀ i ∈ T, ¬ (∀ j ∈ (univ : Finset (Fin m)), ∃ x ∈ T.erase i, j ∈ supp x)),
    ∏ i ∈ T, (cnt i : ℚ) / 8

theorem weight_eq {m k : ℕ} (supp : Fin k → Finset (Fin m)) (cnt : Fin k → ℕ)
    (hc : ∀ i, cnt i ≤ 8) :
    uniform_minimal_transversal_weight 8 (rows supp cnt) = (qweight supp cnt : ℝ) := by
  rw [show rows supp cnt = (univ : Finset (Fin m)).image
    (fun j => (univ : Finset (Fin k × Fin 8)).filter
      (fun c => c.2.val < cnt c.1 ∧ j ∈ supp c.1)) from rfl]
  rw [uniform_transversal_weight_support_formula m k 8 supp cnt hc univ 8]
  unfold qweight
  rw [Rat.cast_sum]
  apply sum_congr
  · apply filter_congr
    intro T _
    exact support_cover_minimal_iff_single_erasures univ supp T
  · intro T _
    simp only [Rat.cast_prod, Rat.cast_div, Rat.cast_natCast]
    norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem counterexample :
    uniform_minimal_transversal_weight 8 (rows oldSupport oldCounts) = (33:ℝ)/128 ∧
    uniform_minimal_transversal_weight 8 (rows newSupport newCounts) = (531:ℝ)/2048 := by
  have hc1 : ∀ i, oldCounts i ≤ 8 := by intro i; fin_cases i <;> decide
  have hc2 : ∀ i, newCounts i ≤ 8 := by intro i; fin_cases i <;> decide
  rw [weight_eq oldSupport oldCounts hc1, weight_eq newSupport newCounts hc2]
  have a : qweight oldSupport oldCounts = (33:ℚ)/128 := by decide +kernel
  have b : qweight newSupport newCounts = (531:ℚ)/2048 := by decide +kernel
  rw [a,b]
  norm_num
end ReplicaCounterexample

open ReplicaCounterexample Finset in
open scoped Classical in
theorem uniform_transversal_replica_splitting_unrestricted_counterexample :
    uniform_minimal_transversal_weight 8 (rows oldSupport oldCounts) = (33:ℝ)/128 ∧
    uniform_minimal_transversal_weight 8 (rows newSupport newCounts) = (531:ℝ)/2048 ∧
    uniform_minimal_transversal_weight 8 (rows oldSupport oldCounts) <
      uniform_minimal_transversal_weight 8 (rows newSupport newCounts) ∧
    ((univ : Finset (Fin 9 × Fin 8)).filter
      (fun c => c.2.val < oldCounts c.1 ∧ (5 : Fin 6) ∈ oldSupport c.1)).card = 12 := by
  obtain ⟨h₁,h₂⟩ := ReplicaCounterexample.counterexample
  refine ⟨h₁,h₂,?_,?_⟩
  · rw [h₁,h₂]; norm_num
  · decide
