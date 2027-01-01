import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricRatio
import AFTD.Kb.Tcs.HypermetricSignedCard
import AFTD.Kb.Tcs.HypermetricDoubleLog

/-!
# hypermetric_unit_log_normalization

Topic: combinatorics   Node: 5cf3fd51b62f

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

For every natural s and positive-entry symmetric real matrix of size 2s+1, take the first s+1 charges positive and the remaining s negative. Send site zero to infinity by setting Dᵢⱼ=2Pᵢ₊₁,ⱼ₊₁/(P₀,ᵢ₊₁P₀,ⱼ₊₁), qᵢ=Pᵢ₊₁,ᵢ₊₁/P₀,ᵢ₊₁² and wᵢ=hᵢ₊₁. Twice the logarithm of the unit hypermetric ratio divided by 2ˢ equals the ordered signed off-diagonal sum of log D plus twice the sum of log q over negative sites.
-/

open Finset

theorem hypermetric_unit_log_normalization (s : ℕ)
    (P : Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) ℝ)
    (hP : P.IsHermitian) (hp : ∀ i j, 0 < P i j) :
    let h : Fin (2 * s + 1) → ℤ := fun i => if i.val ≤ s then 1 else -1
    let N : Finset (Fin (2*s)) := Finset.univ.filter fun i => s ≤ i.val
    let w : Fin (2*s) → ℝ := fun i => if i ∈ N then -1 else 1
    let D : Fin (2*s) → Fin (2*s) → ℝ := fun i j =>
      2 * P i.succ j.succ / (P 0 i.succ * P 0 j.succ)
    let q : Fin (2*s) → ℝ := fun i => P i.succ i.succ / (P 0 i.succ)^2
    2 * Real.log (hypermetric_ratio P h) - 2 * s * Real.log 2 =
      (∑ i, ∑ j ∈ Finset.univ.erase i, w i * w j * Real.log (D i j)) +
        2 * ∑ j ∈ N, Real.log (q j) := by
  intro h N w D q
  have hw (i : Fin (2*s)) : (h i.succ : ℝ) = w i := by
    by_cases hi : s ≤ i.val
    · simp [h,w,N,hi,not_lt.mpr hi]
    · simp [h,w,N,hi,not_le.mp hi]
  have h0 : (h 0 : ℝ) = 1 := by simp [h]
  have size := hypermetric_signed_card s
  change N.card = s ∧ Nᶜ.card = s at size
  have sumw : ∑ i, w i = 0 := by
    have comp : ∑ i ∈ Nᶜ, w i = (s:ℝ) := by
      calc
        _ = ∑ _i ∈ Nᶜ, (1:ℝ) := sum_congr rfl fun i hi => by simp [w,mem_compl.mp hi]
        _ = _ := by simp [size.2]
    have neg : ∑ i ∈ N, w i = -(s:ℝ) := by
      calc
        _ = ∑ _i ∈ N, (-1:ℝ) := sum_congr rfl fun i hi => by simp [w,hi]
        _ = _ := by simp [size.1]
    rw [← sum_compl_add_sum N,comp,neg,add_neg_cancel]
  have d (i : Fin (2*s)) :
      2 * (↑((h i.succ * (h i.succ - 1)) / 2 : ℤ) : ℝ) * Real.log (P i.succ i.succ) =
      if i ∈ N then 2 * Real.log (P i.succ i.succ) else 0 := by
    simp only [h,N,Fin.val_succ,mem_filter,mem_univ,true_and]
    by_cases b : s ≤ i.val
    · norm_num [b,show ¬i.val+1 ≤ s by omega]
    · norm_num [b,show i.val+1 ≤ s by omega]
  let t := fun i : Fin (2*s) => Real.log (P 0 i.succ)
  let f := fun (i j : Fin (2*s)) => w i * w j * Real.log (P i.succ j.succ)
  let full := fun i j => (h i:ℝ) * h j * Real.log (P i j)
  have erased {α : Type} [Fintype α] [DecidableEq α] (i : α) (g : α → ℝ) :
      (∑ j ∈ univ.erase i, g j) = ∑ j, if i = j then 0 else g j := by
    rw [← add_zero (∑ _j ∈ univ.erase i, _), ← sum_erase_add univ
      (fun j => if i = j then 0 else g j) (mem_univ i), if_pos rfl]
    exact congrArg (· + 0) (sum_congr rfl fun j hj => (if_neg (mem_erase.mp hj).1.symm).symm)
  have at0 : (∑ j ∈ univ.erase 0, full 0 j) = ∑ j, w j * t j := by
    rw [erased, Fin.sum_univ_succ]
    simp [full,h0,hw,t,Ne.symm (Fin.succ_ne_zero _)]
  have atS (i : Fin (2*s)) : (∑ j ∈ univ.erase i.succ, full i.succ j) =
      w i * t i + ∑ j ∈ univ.erase i, f i j := by
    have e : P i.succ 0 = P 0 i.succ := by simpa using hP.apply 0 i.succ
    rw [erased,Fin.sum_univ_succ,erased]
    simp [full,h0,hw,t,f,e]
  have row (i : Fin (2*s)) : ∑ j ∈ univ.erase i, w i * w j = -1 := by
    have e := sum_erase_add univ (fun j => w i * w j) (mem_univ i)
    have z : w i * w i = 1 := by unfold w; split <;> norm_num
    rw [← mul_sum univ w (w i),sumw,mul_zero,z] at e
    linarith
  have rwts (g : Fin (2*s) → ℝ) :
      (∑ i, ∑ j ∈ univ.erase i, w i * w j * g i) = -∑ i, g i := by
    simp only [← sum_mul,row,neg_one_mul,sum_neg_distrib]
  have swt : (∑ i, ∑ j ∈ univ.erase i, w i * w j * t j) = -∑ i, t i := by
    rw [← rwts]
    simp_rw [erased]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [mul_comm (w j)]
      by_cases e : i = j
      · subst j
        rfl
      · simp [e,Ne.symm e]
  have lD (i j : Fin (2*s)) :
      w i * w j * Real.log (D i j) =
        w i * w j * Real.log 2 + f i j - w i * w j * t i - w i * w j * t j := by
    simp only [D,f,t]
    rw [Real.log_div (mul_pos (by norm_num) (hp _ _)).ne' (mul_pos (hp _ _) (hp _ _)).ne',
      Real.log_mul (by norm_num) (hp _ _).ne',Real.log_mul (hp _ _).ne' (hp _ _).ne']
    ring
  have lq (i : Fin (2*s)) :
      Real.log (q i) = Real.log (P i.succ i.succ) - 2 * t i := by
    unfold q t
    rw [Real.log_div (hp _ _).ne' (pow_ne_zero _ (hp _ _).ne'),Real.log_pow]
    norm_num
  have wt : (∑ i, w i * t i) = (∑ i, t i) - 2 * ∑ i ∈ N, t i := by
    have e (i : Fin (2*s)) : w i * t i = t i - (if i ∈ N then 2 * t i else 0) := by
      by_cases c : i ∈ N <;> simp [w,c] <;> ring
    simp_rw [e]
    rw [sum_sub_distrib,sum_ite_mem,univ_inter,← mul_sum]
  have diag : (∑ i, 2 * (↑((h i * (h i - 1)) / 2 : ℤ) : ℝ) * Real.log (P i i)) =
      ∑ i ∈ N, 2 * Real.log (P i.succ i.succ) := by
    rw [Fin.sum_univ_succ]
    simp_rw [d]
    rw [sum_ite_mem,univ_inter]
    simp [show h 0 = 1 by simp [h]]
  have off : (∑ i, ∑ j ∈ univ.erase i, full i j) =
      2 * (∑ i, w i * t i) + ∑ i, ∑ j ∈ univ.erase i, f i j := by
    rw [Fin.sum_univ_succ,at0]
    simp_rw [atS]
    rw [sum_add_distrib,two_mul (∑ i, w i * t i),add_assoc]
  rw [hypermetric_double_log P hP hp h,diag,off,wt]
  simp_rw [lD,lq]
  simp only [sum_sub_distrib,sum_add_distrib]
  rw [swt,rwts t,rwts (fun _ => Real.log 2)]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,
    ← mul_sum]
  ring
