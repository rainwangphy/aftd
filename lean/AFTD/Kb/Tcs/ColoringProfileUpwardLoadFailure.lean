import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileTwoListReduction
import AFTD.Kb.Tcs.ColoringProfileTwoListSuffices
import AFTD.Kb.Tcs.ColoringProfileAnchorCost
import AFTD.Kb.Tcs.ColoringProfileFoldedCapFailure
import AFTD.Kb.Tcs.ColoringProfileGreedyClippingFailure

/-!
# coloring_profile_upward_load_failure

Topic: information   Node: 245c14beb80b

Provenance: original. Related work: OP-4256, IN-2886. Unequal sizes, toward coloring_profile_nested_shared_optimum. Whole-row deletion at the first zero from OP-3937, motivated by arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Experiments 84183 and 84188. The exceptional prefix sometimes has to shrink. Calculate the two-list test and compare the valid loads after summing on three successive ranges. The second row has size three, so it fits wholly under any exceptional load of four or more.

Use the existing predicates ColoringDouble.feasible, ColoringDouble.test and ColoringAnchor.valid and the real-valued ColoringAnchor.cost. Let s, r, u and v be functions from Fin 3 to the naturals given by (8,3,7), (4,0,4), (4,1,0) and (0,1,3), respectively. Set z to the real number 14/141. The following conjunction holds. The indices 0 and 2 in Fin 3 are distinct, s i ≤ s 0 and 2 ≤ s i for every i, 0 < z, and (s 0)z < 1. ColoringDouble.feasible 0 2 s 4 r u v and ColoringDouble.test 0 2 s 4 r u v z both hold. Every k satisfying ColoringAnchor.valid s k 0 and 4 ≤ k 2 has 0 < ColoringAnchor.cost s k 0 z. The vector of natural loads (8,1,2) satisfies ColoringAnchor.valid s (8,1,2) 0 and ColoringAnchor.cost s (8,1,2) 0 z < 0.
-/

namespace ColoringDirection
open Finset ColoringDouble

set_option maxHeartbeats 900000

lemma twoTest :
    test 0 2 ![8,3,7] 4 ![4,0,4] ![4,1,0] ![0,1,3] (14/141) := by
  have fac :
      factors ![8,3,7] ![4,0,4] ![4,1,0] ![0,1,3] (14/141) =
        ![1,127/141,1] := by
    funext i
    fin_cases i <;> norm_num [factors,Matrix.cons_val,Matrix.cons_val_two]
  simp only [test,fac,right,mixed,Fin.sum_univ_three,ColoringFold.massThree]
  norm_num [Matrix.cons_val,Matrix.cons_val_two,min_def]

lemma ordered (r k : ℕ) (hr : r ≤ k) (hk : k ≤ 7) :
    let z : ℝ := 14/141
    let d := 1 - ((3-r : ℕ) : ℝ) * z
    let e := 1 - ((7-k : ℕ) : ℝ) * z
    ColoringAnchor.cost ![8,3,7] ![8,r,k] 0 z =
      d*e - z * (8 * (d*e) + k * (d*(1-e)) + r*(1-d)) := by
  intro z d e
  unfold ColoringAnchor.cost
  simp only [Fin.prod_univ_three]
  change (1 - ((8-8 : ℕ) : ℝ)*z) * d * e -
    z * (∑ x : Fin 8, (if x.val < 8 then (1:ℝ) else 1 - ((8-8 : ℕ) : ℝ)*z) *
      (if x.val < r then (1:ℝ) else d) * (if x.val < k then (1:ℝ) else e)) = _
  simp only [Nat.sub_self,Nat.cast_zero,zero_mul,sub_zero,ite_self,one_mul]
  have slot (x : Fin 8) :
      (if x.val < r then (1:ℝ) else d) * (if x.val < k then (1:ℝ) else e) =
      d*e + (if x.val < k then d*(1-e) else 0) + (if x.val < r then 1-d else 0) := by
    split_ifs <;> first | omega | ring
  rw [sum_congr rfl (fun x _ => slot x),sum_add_distrib,sum_add_distrib,
    ColoringGap.prefixSum (show k ≤ 8 by omega), ColoringGap.prefixSum (show r ≤ 8 by omega),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

lemma clipped (r k : ℕ) (hr : r ≤ 3) (kl : 4 ≤ k) (hk : k ≤ 7) :
    0 < ColoringAnchor.cost ![8,3,7] ![8,r,k] 0 (14/141) := by
  have val := ordered r k (by omega) hk
  dsimp only at val
  rw [val]
  interval_cases r <;> interval_cases k <;> norm_num

lemma unclipped : ColoringAnchor.cost ![8,3,7] ![8,1,2] 0 (14/141) < 0 := by
  have val := ordered 1 2 (by decide) (by decide)
  dsimp only at val
  rw [val]
  norm_num

end ColoringDirection

open ColoringDouble ColoringAnchor in
theorem coloring_profile_upward_load_failure :
    let s : Fin 3 → ℕ := ![8,3,7]
    let r : Fin 3 → ℕ := ![4,0,4]
    let u : Fin 3 → ℕ := ![4,1,0]
    let v : Fin 3 → ℕ := ![0,1,3]
    let z : ℝ := 14/141
    (0 : Fin 3) ≠ 2 ∧ (∀ i, s i ≤ s 0) ∧ (∀ i, 2 ≤ s i) ∧
    0 < z ∧ (s 0 : ℝ)*z < 1 ∧ feasible 0 2 s 4 r u v ∧ test 0 2 s 4 r u v z ∧
    (∀ k, valid s k 0 → 4 ≤ k 2 → 0 < cost s k 0 z) ∧
    valid s ![8,1,2] 0 ∧ cost s ![8,1,2] 0 z < 0 := by
  dsimp only
  refine ⟨by decide,by decide,by decide,by norm_num,by norm_num,
    by unfold feasible; decide,ColoringDirection.twoTest,?_,
    by unfold valid; decide,ColoringDirection.unclipped⟩
  intro k val cap
  have eq : k = ![8,k 1,k 2] := by
    funext i
    fin_cases i
    · exact val.1
    · rfl
    · rfl
  rw [eq]
  exact ColoringDirection.clipped _ _ (val.2.2 1) cap (val.2.2 2)
