import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionLogCubic
import AFTD.Kb.Tcs.BooleanAnalysisWalshExpansion
import AFTD.Kb.Tcs.BooleanAnalysisBoolCube
import AFTD.Kb.Tcs.BooleanAnalysisChiS
import AFTD.Kb.Tcs.BooleanAnalysisBooleanFunc
import AFTD.Kb.Tcs.BooleanAnalysisFourierCoeff
import AFTD.Kb.Tcs.BooleanAnalysisFlipBit
import AFTD.Kb.Tcs.BooleanAnalysisChiSFlipBit

/-!
# matching_retention_projected_gradient

Topic: combinatorics   Node: ef22c7251b13

Provenance: helper lemma. IN-3377, OP-4566. Multi-site variance argument toward arXiv:1801.05471 Conjecture 3. Compare arXiv:2603.18948 Theorem 1.2.

For a function taking values between zero and q on the Boolean cube, fix any subcube with free sites U. At any point x the sum of squares of the partial Fourier sums over frequencies meeting U in a single prescribed site, summed over all such sites, is at most q²/4.
-/

namespace Retain.Reserve.Multi

open BooleanAnalysis Finset
variable {n : ℕ}

/-- Collect all frequencies with the same trace on a set of free coordinates. -/
noncomputable def sliceEval (f : BooleanFunc n) (U T : Finset (Fin n))
    (x : BoolCube n) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S ∩ U = T),
    fourierCoeff f S * chiS S x

lemma sliceEval_empty (f : BooleanFunc n) (x : BoolCube n) :
    sliceEval f ∅ ∅ x = f x := by
  simpa [sliceEval] using (walsh_expansion f x).symm

lemma sliceEval_insert (f : BooleanFunc n) (U T : Finset (Fin n))
    (j : Fin n) (hj : j ∉ T) (x : BoolCube n) :
    sliceEval f (insert j U) T x =
      (sliceEval f U T x + sliceEval f U T (flipBit x j)) / 2 := by
  have eq (S : Finset (Fin n)) :
      S ∩ insert j U = T ↔ S ∩ U = T ∧ j ∉ S := by
    by_cases h : j ∈ S
    · have bad : S ∩ insert j U ≠ T := by
        intro e
        exact hj (e ▸ (mem_inter.mpr ⟨h, mem_insert_self j U⟩ : j ∈ S ∩ insert j U))
      simp only [bad,h,not_true_eq_false,and_false]
    · have a : S ∩ insert j U = S ∩ U := by
        ext k
        by_cases hk : k = j
        · subst k
          simp [h]
        · simp [hk]
      simp only [a, h, not_false_eq_true, and_true]
  unfold sliceEval
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, Finset.sum_div]
  refine sum_congr rfl fun S _ => ?_
  simp only [eq S, chiS_flipBit]
  by_cases hs : S ∩ U = T <;> by_cases h : j ∈ S <;>
    simp only [hs, h, and_true, and_false, not_true_eq_false, not_false_eq_true,
      if_true, if_false] <;> ring

lemma sliceEval_insert_new (f : BooleanFunc n) (U : Finset (Fin n))
    (j : Fin n) (hj : j ∉ U) (x : BoolCube n) :
    sliceEval f (insert j U) {j} x =
      (sliceEval f U ∅ x - sliceEval f U ∅ (flipBit x j)) / 2 := by
  have eq (S : Finset (Fin n)) :
      S ∩ insert j U = {j} ↔ S ∩ U = ∅ ∧ j ∈ S := by
    constructor
    · intro e
      have a : j ∈ S ∩ insert j U := by rw [e]; exact mem_singleton_self _
      refine ⟨eq_empty_iff_forall_notMem.mpr ?_, (mem_inter.mp a).1⟩
      intro k hk
      obtain ⟨ks,ku⟩ := mem_inter.mp hk
      have b : k ∈ S ∩ insert j U := mem_inter.mpr ⟨ks,mem_insert_of_mem ku⟩
      rw [e,mem_singleton] at b
      exact hj (b ▸ ku)
    · rintro ⟨a,h⟩
      ext k
      by_cases hk : k = j
      · subst k
        simp [h]
      · have b : k ∉ S ∩ U := by rw [a]; exact notMem_empty _
        simp only [mem_inter] at b
        simpa [hk] using b
  unfold sliceEval
  rw [sum_filter, sum_filter, sum_filter, ← sum_sub_distrib, Finset.sum_div]
  refine sum_congr rfl fun S _ => ?_
  simp only [eq S, chiS_flipBit]
  by_cases hs : S ∩ U = ∅ <;> by_cases h : j ∈ S <;>
    simp only [hs, h, and_true, and_false, if_true, if_false] <;> ring

/-- Conditional first-degree energy, including the centered conditional mean. -/
lemma slice_spread (f : BooleanFunc n) {q : ℝ} (h : ∀ x, 0 ≤ f x ∧ f x ≤ q)
    (U : Finset (Fin n)) (x : BoolCube n) :
    (sliceEval f U ∅ x - q/2)^2 + (∑ i ∈ U, (sliceEval f U {i} x)^2) ≤ q^2/4 := by
  induction U using Finset.induction_on generalizing x with
  | empty =>
    rw [sliceEval_empty, sum_empty, add_zero]
    nlinarith only [mul_nonneg (h x).1 (sub_nonneg.mpr (h x).2)]
  | @insert j U hj ih =>
    let y := flipBit x j
    have avg : (∑ i ∈ U, (sliceEval f (insert j U) {i} x)^2) ≤
        ((∑ i ∈ U, (sliceEval f U {i} x)^2) +
          (∑ i ∈ U, (sliceEval f U {i} y)^2)) / 2 := by
      rw [← sum_add_distrib, Finset.sum_div]
      refine sum_le_sum fun i hi => ?_
      have hji : j ∉ ({i} : Finset (Fin n)) := by
        intro hm
        exact hj ((mem_singleton.mp hm).symm ▸ hi)
      rw [sliceEval_insert f U _ j hji]
      dsimp only [y]
      nlinarith only [sq_nonneg (sliceEval f U {i} x - sliceEval f U {i} (flipBit x j))]
    rw [sum_insert hj, sliceEval_insert_new f U j hj, sliceEval_insert f U ∅ j (notMem_empty _)]
    dsimp only [y] at avg
    linarith only [avg, ih x, ih (flipBit x j)]

end Retain.Reserve.Multi

open BooleanAnalysis Finset Retain.Reserve.Multi in
/-- For a function taking values between zero and q on the Boolean cube, fix any subcube with free sites U. At any point x the sum of squares of the partial Fourier sums over frequencies meeting U in a single prescribed site, summed over all such sites, is at most q²/4. -/
theorem matching_retention_projected_gradient {n : ℕ} (f : BoolCube n → ℝ) {q : ℝ}
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ q) (U : Finset (Fin n)) (x : BoolCube n) :
    (∑ i ∈ U, (∑ S ∈ univ.filter (fun S : Finset (Fin n) => S ∩ U = {i}),
      fourierCoeff f S * chiS S x)^2) ≤ q^2/4 := by
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (slice_spread f h U x)
