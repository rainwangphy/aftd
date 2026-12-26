import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSingleDeletionOrientation

/-!
# mms_seventh_bid_response_of_weighted_offers

Topic: fair_division   Node: 8e919059526a

Provenance: helper lemma. OP-4106, IN-2833. Variable-height extension of the disjoint-offer test to intersecting bundles and arbitrary item prices. Local bid responses for subadditive_one_seventh_mms. See state/campaigns/subadditive_one_seventh_mms/response.md and arXiv:2612.31277 §3.

For each offer i on a finite set Aᵢ let nonnegative item weights wᵢ give weight at least one to the part of Aᵢ outside any board with no winning subbundle for the second player. Take a distribution p on offers. Suppose the sum over offers containing any fixed good of pᵢ times the total weight on Aᵢ is at most 2δ, with δ positive. Against any nonnegative rival bid measure on integer bids from zero to L with first moment at most b per item there is a finite independent response lottery with the same cap and moment bound and loss of mass at most δ. Loss means that the goods won including ties contain no second-player winning subbundle.
-/

set_option maxHeartbeats 2200000
set_option maxRecDepth 2400
namespace MmsHeight
open Finset
open scoped Classical
noncomputable section
variable {α I : Type} [Fintype α] [DecidableEq α] [Fintype I] {L : ℕ}

def bid (A : Finset α) (L t : ℕ) (e : α) : Fin (L+1) :=
  if e ∈ A then ⟨min L t,by omega⟩ else 0

lemma count (d y : ℕ) :
    (∑ t : Fin (d+1), if t.val < y then (1:ℝ) else 0) ≤ y := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h : (univ.filter fun t : Fin (d+1) => t.val < y).card ≤ (range y).card :=
    card_le_card_of_injOn Fin.val (fun t ht => mem_range.mpr (mem_filter.mp ht).2)
      (fun _ _ _ _ ne => Fin.ext ne)
  rw [card_range] at h
  exact_mod_cast h

omit [Fintype α] in
lemma mean (A : Finset α) (L d : ℕ) (e : α) :
    (∑ t : Fin (d+1), ((bid A L t.val e).val:ℝ)) ≤
      if e ∈ A then ((d:ℝ)+1) * d / 2 else 0 := by
  by_cases a : e ∈ A
  · rw [if_pos a,le_div_iff₀ (by norm_num),mul_two]
    conv_lhs =>
      rhs
      rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (d+1)))]
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _t : Fin (d+1), (d:ℝ) := by
        apply sum_le_sum
        intro t _
        have h : min L t.val + min L (Fin.rev t).val ≤ d := by
          rw [Fin.val_rev]
          omega
        simp only [bid,if_pos a,Fin.revPerm_apply]
        exact_mod_cast h
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; rfl
  simp [bid,a]

lemma avg (W : Finset α → Prop) (A : Finset α) (w : α → ℝ)
    (nw : ∀ e, 0 ≤ w e)
    (price : ∀ S : Finset α, (¬ ∃ T ⊆ S, MmsPicking.play T W false) →
      1 ≤ ∑ e ∈ A \ S, w e)
    (d : ℕ) (b : ℝ)
    (Y : (α → Fin (L+1)) → ℝ) (hy : ∀ y, 0 ≤ Y y)
    (cy : ∀ e : α, (∑ y, Y y * ((y e).val : ℝ)) ≤ b) :
    (∑ t : Fin (d+1), ∑ y, Y y *
      (if ∃ T ⊆ univ.filter (fun e => y e ≤ bid A L t.val e), MmsPicking.play T W false
        then (0:ℝ) else 1)) ≤ (∑ e ∈ A, w e) * b := by
  let f (t : Fin (d+1)) (y : α → Fin (L+1)) : ℝ :=
    if ∃ T ⊆ univ.filter (fun e => y e ≤ bid A L t.val e), MmsPicking.play T W false
      then 0 else 1
  have pay (t : Fin (d+1)) (y : α → Fin (L+1)) :
      f t y ≤ ∑ e ∈ A, w e * if t.val < (y e).val then 1 else 0 := by
    have nn (e : α) : 0 ≤ w e * if t.val < (y e).val then 1 else 0 :=
      mul_nonneg (nw e) (by split <;> norm_num)
    unfold f
    split
    · exact sum_nonneg fun e _ => nn e
    next h =>
      apply (price _ h).trans
      refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sdiff_subset (by
        intro e _ _
        exact nn e))
      intro e he
      obtain ⟨inA,notS⟩ := mem_sdiff.mp he
      have lt : t.val < (y e).val := by
        by_contra! v
        apply notS
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        simp only [bid,if_pos inA,Fin.le_def]
        omega
      simp [lt]
  change (∑ t, ∑ y, Y y * f t y) ≤ _
  calc
    _ ≤ ∑ t : Fin (d+1), ∑ y, Y y * ∑ e ∈ A, w e * if t.val < (y e).val then 1 else 0 :=
      sum_le_sum fun t _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (pay t y) (hy y)
    _ ≤ ∑ y, ∑ e ∈ A, w e * (Y y * (y e).val) := by
      rw [sum_comm]
      apply sum_le_sum
      intro y _
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro e _
      rw [← mul_sum,← mul_sum,mul_left_comm (Y y)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (count d _) (hy y)) (nw e)
    _ ≤ _ := by
      rw [sum_comm,sum_mul]
      apply sum_le_sum
      intro e _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (cy e) (nw e)

end
end MmsHeight

open Finset MmsHeight

open scoped Classical in
theorem mms_seventh_bid_response_of_weighted_offers {α I : Type} [Fintype α] [DecidableEq α] [Fintype I]
    (W : Finset α → Prop)
    (A : I → Finset α) (w : I → α → ℝ) (nw : ∀ i e, 0 ≤ w i e)
    (price : ∀ i S, (¬ ∃ T ⊆ S, MmsPicking.play T W false) → 1 ≤ ∑ e ∈ A i \ S, w i e)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (δ : ℝ) (hd : 0 < δ)
    (load : ∀ e, (∑ i, if e ∈ A i then p i * (∑ a ∈ A i, w i a) else 0) ≤ 2 * δ)
    (L : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (Y : (α → Fin (L+1)) → ℝ) (hy : ∀ y, 0 ≤ Y y)
    (cy : ∀ e : α, (∑ y, Y y * ((y e).val : ℝ)) ≤ b) :
    ∃ (d : ℕ) (X : Fin d → α → Fin (L+1)) (u : Fin d → ℝ),
      (∀ i, 0 ≤ u i) ∧ (∑ i, u i) = 1 ∧
      (∀ e : α, (∑ i, u i * ((X i e).val : ℝ)) ≤ b) ∧
      (∑ i, ∑ y : α → Fin (L+1), u i * Y y *
        (if ∃ T ⊆ Finset.univ.filter (fun e => y e ≤ X i e), MmsPicking.play T W false
          then (0 : ℝ) else 1)) ≤ δ := by
  classical
  let c (i : I) := ∑ a ∈ A i, w i a
  have nc (i : I) : 0 ≤ c i := sum_nonneg (fun a _ => nw i a)
  let d (i : I) := ⌊c i * b / δ⌋₊
  let r (i : I) := p i / (d i + (1:ℝ))
  have rn (i : I) : 0 ≤ r i := div_nonneg (hp i) (by positivity)
  have idr (i : I) : r i * ((d i:ℝ) + 1) = p i := div_mul_cancel₀ _ (by positivity)
  let H := Σ i, Fin (d i+1)
  let g := (Fintype.equivFin H).symm
  let x := fun j : H => bid (A j.1) L j.2.val
  let v := fun j : H => r j.1
  refine ⟨_,fun j => x (g j),fun j => v (g j),fun j => rn _,?_,?_,?_⟩
  · rw [Equiv.sum_comp g v,Fintype.sum_sigma,← total]
    apply sum_congr rfl
    intro i _
    change (∑ _t : Fin (d i+1), r i) = p i
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm,idr]
  · intro e
    rw [Equiv.sum_comp g (fun j => v j * ((x j e).val:ℝ)),Fintype.sum_sigma]
    calc
      _ ≤ ∑ i, (if e ∈ A i then p i * c i else 0) * (b/(2*δ)) := by
        refine sum_le_sum fun i _ => ?_
        change (∑ t : Fin (d i+1), r i * ((bid (A i) L t.val e).val:ℝ)) ≤ _
        rw [← mul_sum]
        apply (mul_le_mul_of_nonneg_left (mean (A i) L (d i) e) (rn i)).trans
        by_cases h : e ∈ A i
        · rw [if_pos h,if_pos h,← mul_div_assoc,← mul_assoc,idr]
          have le : (d i:ℝ) ≤ c i * b / δ := Nat.floor_le (div_nonneg (mul_nonneg (nc i) hb) hd.le)
          calc
            _ ≤ p i * (c i * b / δ) / 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le (hp i)) (by norm_num)
            _ = _ := by ring
        simp [h]
      _ ≤ (2*δ) * (b/(2*δ)) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (load e) (by positivity)
      _ = b := by field_simp
  let f (a : H) := ∑ y, v a * Y y *
    (if ∃ T ⊆ univ.filter (fun e => y e ≤ x a e), MmsPicking.play T W false then (0:ℝ) else 1)
  change (∑ j, f (g j)) ≤ δ
  rw [Equiv.sum_comp g f,Fintype.sum_sigma]
  calc
    _ ≤ ∑ i, p i * δ := by
      refine sum_le_sum fun i _ => ?_
      simp only [f,v,x,mul_assoc,← mul_sum]
      have est := mul_le_mul_of_nonneg_left (MmsHeight.avg W (A i) (w i) (nw i)
        (price i) (d i) b Y hy cy) (rn i)
      refine le_of_eq_of_le ?_ (est.trans ?_)
      · congr 1
        apply sum_congr rfl
        intro t _
        apply sum_congr rfl
        intro y _
        split_ifs <;> rfl
      have hi : c i * b ≤ ((d i:ℝ)+1)*δ := (div_le_iff₀ hd).mp (Nat.lt_floor_add_one _).le
      exact (mul_le_mul_of_nonneg_left hi (rn i)).trans (by rw [← mul_assoc,idr])
    _ = δ := by rw [← sum_mul,total,one_mul]
