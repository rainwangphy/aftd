import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricLorentzianOfHyperplane
import AFTD.Kb.Tcs.HypermetricSignedCard
import AFTD.Kb.Tcs.HypermetricRatio
import AFTD.Kb.Tcs.IsPosLorentzian
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# hypermetric_matched_witness

Topic: combinatorics   Node: a21579e006a9

Provenance: helper lemma. OP-4383, matched family adapted from the lower-bound construction in arXiv:2612.38194, Section 4.

Let s≥1 be natural and 0<t<1. With charges +1 on indices 0 through s and −1 on the remaining s, there exists a positive Lorentzian matrix P on Fin (2s+1) whose negative diagonal ratios Pᵢᵢ/P₀ᵢ² all equal t(2−t) and whose hypermetric ratio is ((2−t)/(1+t−t²))ˢ.
-/

open Matrix Finset in
theorem hypermetric_matched_witness (s : ℕ) (hs : 1 ≤ s) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    let h : Fin (2*s+1) → ℤ := fun i => if i.val ≤ s then 1 else -1
    ∃ P : Matrix (Fin (2*s+1)) (Fin (2*s+1)) ℝ, is_pos_lorentzian P ∧
      (∀ i : Fin (2*s+1), s < i.val → P i i / (P 0 i)^2 = t*(2-t)) ∧
      hypermetric_ratio P h = ((2-t)/(1+t-t^2))^s := by
  intro h
  let a : Fin (2*s+1) → ℝ := fun i =>
    if i.val = 0 then 0 else if i.val ≤ s then 1-t^2 else 1-t
  let k : Fin (2*s+1) → Fin (s+1) := fun i =>
    ⟨if i.val ≤ s then i.val else i.val-s,by split <;> omega⟩
  let U : Matrix (Fin (2*s+1)) (Fin (s+1)) ℝ := of fun i => Pi.single (k i) (a i)
  let P : Matrix (Fin (2*s+1)) (Fin (2*s+1)) ℝ :=
    of fun i j => 1 - (U * Uᵀ) i j
  have val (i j) : P i j = 1 - if k i = k j then a i * a j else 0 := by
    simp [P, Matrix.mul_apply,U,Pi.single_apply,ite_mul,mul_ite,eq_comm (a:=k j) (b:=k i)]
  have sym : P.IsHermitian := by
    ext i j
    simp only [conjTranspose_apply,star_trivial,val]
    simp only [eq_comm (a:=k j),mul_comm (a j)]
  have bound (i) : 0 ≤ a i ∧ a i < 1 := by
    unfold a
    split_ifs <;> constructor <;> nlinarith
  have pos (i j) : 0 < P i j := by
    rw [val]
    split
    · exact sub_pos.mpr (mul_lt_one_of_nonneg_of_lt_one_left (bound i).1 (bound i).2 (bound j).2.le)
    · norm_num
  have lor : is_pos_lorentzian P := by
    apply hypermetric_lorentzian_of_hyperplane P sym pos (fun _ => 1)
    intro x hx
    have e : P *ᵥ x = -((U * Uᵀ) *ᵥ x) := by
      ext i
      simp only [P,mulVec,dotProduct,of_apply,sub_mul,one_mul,sum_sub_distrib,Pi.neg_apply]
      simp only [dotProduct,one_mul] at hx
      rw [hx,zero_sub]
    rw [e,dotProduct_neg,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
    exact neg_nonpos.mpr (sum_nonneg fun i _ => mul_self_nonneg _)
  have row (i) : P 0 i = 1 := by simp [val,a]
  have di (i : Fin (2*s+1)) (hi : s < i.val) : P i i = t*(2-t) := by
    simp only [val,a,if_true,if_neg (not_le.mpr hi),if_neg (show i.val ≠ 0 by omega)]
    ring
  refine ⟨P,lor,fun i hi => by rw [row,di i hi]; ring,?_⟩
  let N : Finset (Fin (2*s)) := univ.filter fun i => s ≤ i.val
  have card : N.card = s ∧ Nᶜ.card = s := hypermetric_signed_card s
  have diag : (∏ i, (P i i) ^ ((h i * (h i - 1)) / 2)) = (t*(2-t))^s := by
    rw [Fin.prod_univ_succ]
    simp only [row,_root_.one_zpow,one_mul]
    calc
      _ = ∏ i, if i ∈ N then t*(2-t) else 1 := by
        refine prod_congr rfl fun i _ => ?_
        by_cases e : s ≤ i.val
        · have hi : s < i.succ.val := by simp [e]
          rw [di _ hi]
          norm_num [N,h,e,not_lt.mpr e]
        · norm_num [h,N,e,not_le.mp e]
      _ = _ := by rw [← prod_filter]; simp [card.1]
  have off (i : Fin (2*s)) :
      (∏ j ∈ Ioi i.succ, P i.succ j ^ (h i.succ * h j)) =
      if i ∈ Nᶜ then (t*(1+t-t^2))⁻¹ else 1 := by
    have dif (j : Fin (2*s+1)) (hj : j ∈ Ioi i.succ)
        (ne : j.val ≠ i.val+1+s) : k i.succ ≠ k j := by
      have hlt := Fin.lt_def.mp (mem_Ioi.mp hj)
      intro same
      have eq := congrArg Fin.val same
      simp only [k,Fin.val_succ] at eq hlt
      split_ifs at eq <;> omega
    by_cases e : i.val < s
    · have he : i ∈ Nᶜ := by simp [N,e]
      rw [if_pos he]
      let j : Fin (2*s+1) := ⟨i.val+1+s,by omega⟩
      have hj : j ∈ Ioi i.succ := mem_Ioi.mpr (Fin.lt_def.mpr (by simp only [j,Fin.val_succ]; omega))
      rw [prod_eq_single_of_mem j hj (fun l hl hlj => by
        rw [val,if_neg (dif l hl fun eq => hlj (Fin.ext eq)),sub_zero,_root_.one_zpow])]
      have hi : i.succ.val ≤ s := by simp [e]
      have hj' : s < j.val := by simp only [j]; omega
      have same : k i.succ = k j := by
        apply Fin.ext
        simp only [k,if_pos hi,if_neg (not_le.mpr hj')]
        simp [j]
      rw [val,if_pos same]
      simp only [h,a,if_pos hi,if_neg (not_le.mpr hj'),if_neg (show j.val ≠ 0 by omega),
        if_neg (show i.succ.val ≠ 0 by simp),one_mul,_root_.zpow_neg_one]
      congr 1
      ring
    · have he : i ∉ Nᶜ := by simp [N,not_lt.mp e]
      rw [if_neg he]
      exact prod_eq_one fun j hj => by
        rw [val,if_neg (dif j hj (by omega)),sub_zero,_root_.one_zpow]
  unfold hypermetric_ratio
  rw [diag,Fin.prod_univ_succ (f := fun i => ∏ j ∈ Ioi i, P i j ^ (h i*h j))]
  simp only [row,_root_.one_zpow,prod_const_one,one_mul,off]
  rw [← prod_filter]
  simp only [filter_mem_eq_inter,univ_inter,prod_const,card.2,← mul_pow]
  congr 1
  rw [← div_eq_mul_inv, mul_div_mul_left _ _ ht.ne']
