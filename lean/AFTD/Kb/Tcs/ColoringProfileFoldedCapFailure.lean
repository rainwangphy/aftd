import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileTwoListReduction
import AFTD.Kb.Tcs.ColoringProfileTwoListSuffices
import AFTD.Kb.Tcs.ColoringProfileAnchorCost
import AFTD.Kb.Tcs.ColoringProfileGreedyClippingFailure

/-!
# coloring_profile_folded_cap_failure

Topic: information   Node: 6de099fc577d

Provenance: original. Related work: OP-4256, IN-2886. Unequal sizes, toward coloring_profile_nested_shared_optimum. Whole-row deletion at the first zero from OP-3937, motivated by arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Experiments 84012 and 84014. The proposed restriction to each row's greatest pair overlap fails even if the exceptional row has unrestricted load. Evaluate the two-list mass with one satellite. The capped costs collapse to ten values by the prefix-sum formula. Giving the satellite one further slot permits a negative cost.

In the two-list comparison take sizes (20,8,4), h=0,l=2,m=2, r=(2,0,2), u=(18,1,0), v=(0,1,2) and z=2000/41551. The indices are distinct, size 20 is largest, all sizes are at least two, z is positive, 20z<1 and the feasible and test predicates hold. The cap r 1+max (u 1) (v 1) equals one. Every valid load vector k with k 1 at most one has strictly positive anchor cost. The valid loads (20,2,2) instead have strictly negative cost.
-/

namespace ColoringFold
open Finset ColoringDouble

set_option maxHeartbeats 1500000

lemma massThree (z d : ℝ) (k : Fin 3 → ℕ) (n : ℕ) :
    mass z ![1,d,1] k n =
      z * ((n : ℝ) + (min (k 1) n : ℕ) * (d⁻¹-1)) := by
  unfold mass
  congr 1
  calc
    _ = ∑ j : Fin n, ((1 : ℝ) +
          if j.val < min (k 1) n then d⁻¹-1 else 0) := by
      refine sum_congr rfl fun j _ => ?_
      rw [Fin.prod_univ_three]
      change (if j.val < k 0 then (1 : ℝ)⁻¹ else 1) *
          (if j.val < k 1 then d⁻¹ else 1) *
          (if j.val < k 2 then (1 : ℝ)⁻¹ else 1) = _
      simp only [inv_one,ite_self,one_mul,mul_one,lt_min_iff,and_iff_left j.isLt]
      split_ifs <;> ring
    _ = _ := by
      rw [sum_add_distrib,ColoringGap.prefixSum (min_le_right _ _),sum_const,
        card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

lemma twoTest :
    test 0 2 ![20,8,4] 2 ![2,0,2] ![18,1,0] ![0,1,2] (2000/41551) := by
  have fac :
      factors ![20,8,4] ![2,0,2] ![18,1,0] ![0,1,2] (2000/41551) =
        ![1,29551/41551,1] := by
    funext i
    fin_cases i <;> norm_num [factors,Matrix.cons_val,Matrix.cons_val_two]
  simp only [test,fac,right,mixed,Fin.sum_univ_three,massThree]
  norm_num [Matrix.cons_val,Matrix.cons_val_two,min_def]

lemma costThree (a b c r k : ℕ) (hr : r ≤ 1 ∨ (r = k ∧ 0 < k))
    (hra : r ≤ a) (hk : k ≤ a) (z : ℝ) :
    let u := 1 - ((b-r : ℕ) : ℝ) * z
    let v := 1 - ((c-k : ℕ) : ℝ) * z
    ColoringAnchor.cost ![a,b,c] ![a,r,k] 0 z = u*v -
      z * (a * (u*v) + k * (u*(1-v)) + r * ((1-u)*(if k = 0 then v else 1))) := by
  intro u v
  unfold ColoringAnchor.cost
  simp only [Fin.prod_univ_three]
  change (1 - ((a-a : ℕ) : ℝ) * z) * u * v -
    z * (∑ j : Fin a, (if j.val < a then (1 : ℝ) else 1 - ((a-a : ℕ) : ℝ) * z) *
      (if j.val < r then (1 : ℝ) else u) * (if j.val < k then (1 : ℝ) else v)) = _
  simp only [Nat.sub_self,Nat.cast_zero,zero_mul,sub_zero,ite_self,one_mul]
  rcases hr with small | ⟨eq,pos⟩
  · rw [ColoringGap.sumTwo small hra hk u v]
  subst r
  have both : (∑ j : Fin a, (if j.val < k then (1 : ℝ) else u) *
      (if j.val < k then (1 : ℝ) else v)) = a*(u*v) + k*(1-u*v) := by
    calc
      _ = ∑ j : Fin a, (u*v + if j.val < k then 1-u*v else 0) := by
        refine sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      _ = _ := by
        rw [sum_add_distrib,ColoringGap.prefixSum hk,sum_const,card_univ,
          Fintype.card_fin,nsmul_eq_mul]
  rw [both,if_neg pos.ne']
  ring

lemma clipped (r k : ℕ) (hr : r ≤ 1) (hk : k ≤ 4) :
    0 < ColoringAnchor.cost ![20,8,4] ![20,r,k] 0 (2000/41551) := by
  have val := costThree 20 8 4 r k (Or.inl hr) (by omega) (by omega) (2000/41551)
  dsimp only at val
  rw [val]
  interval_cases r <;> interval_cases k <;> norm_num

lemma unclipped : ColoringAnchor.cost ![20,8,4] ![20,2,2] 0 (2000/41551) < 0 := by
  have val := costThree 20 8 4 2 2 (by decide) (by decide) (by decide) (2000/41551)
  dsimp only at val
  rw [val]
  norm_num

end ColoringFold

open ColoringDouble ColoringAnchor in
theorem coloring_profile_folded_cap_failure :
    let s : Fin 3 → ℕ := ![20,8,4]
    let r : Fin 3 → ℕ := ![2,0,2]
    let u : Fin 3 → ℕ := ![18,1,0]
    let v : Fin 3 → ℕ := ![0,1,2]
    let z : ℝ := 2000/41551
    (0 : Fin 3) ≠ 2 ∧ (∀ i, s i ≤ s 0) ∧ (∀ i, 2 ≤ s i) ∧
    0 < z ∧ (s 0 : ℝ)*z < 1 ∧ feasible 0 2 s 2 r u v ∧ test 0 2 s 2 r u v z ∧
    r 1 + max (u 1) (v 1) = 1 ∧
    (∀ k, valid s k 0 → k 1 ≤ 1 → 0 < cost s k 0 z) ∧
    valid s ![20,2,2] 0 ∧ cost s ![20,2,2] 0 z < 0 := by
  dsimp only
  refine ⟨by decide,by decide,by decide,by norm_num,by norm_num,
    by unfold feasible; decide,ColoringFold.twoTest,by decide,?_,
    by unfold valid; decide,ColoringFold.unclipped⟩
  intro k val cap
  have eq : k = ![20,k 1,k 2] := by
    funext i
    fin_cases i
    · exact val.1
    · rfl
    · rfl
  rw [eq]
  exact ColoringFold.clipped _ _ cap (val.2.2 2)
