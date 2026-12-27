import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileTwoListReduction
import AFTD.Kb.Tcs.ColoringProfileTwoListSuffices
import AFTD.Kb.Tcs.ColoringProfileAnchorCost
import AFTD.Kb.Tcs.ColoringProfileHittingToNested

/-!
# coloring_profile_two_list_gain

Topic: information   Node: 9c71bbb1c67b

Provenance: helper lemma. OP-4256, IN-2886. Unequal sizes, toward coloring_profile_nested_shared_optimum. Whole-row deletion at the first zero from OP-3937, motivated by arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Use the product rearrangement from the hitting-row comparison. Concatenate two blocks, then extend each marked subset arbitrarily. Linearize the product of all slot multipliers, retaining a contribution from increasing existing marks and a separate term for fresh marks.

For positive z, two lists of slots have lengths m and n−m where m≤n. Row i has prefix lengths r i≤m and u i≤n−m, plus e i extra slots with r i+u i+e i≤n. Its factors satisfy 0<f i≤d i≤1. With mass defined in ColoringDouble, the mass of the aligned single list of length n, loads r+u+e and factors f, is at least the sum of the two masses for r and u at factors d, plus the sum over rows i of (d i/f i−1) times the old second-list mass through u i, plus e i z (1/f i−1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ColoringMove
noncomputable section
open Finset ColoringDouble

variable {t n m : ℕ} {r u e : Fin t → ℕ} {z : ℝ} {d f : Fin t → ℝ}

lemma splitSum (hm : m ≤ n) {α : Type} [AddCommMonoid α] (F G : ℕ → α) :
    (∑ x : Fin n, if x.val < m then F x.val else G (x.val - m)) =
      (∑ x : Fin m, F x.val) + ∑ x : Fin (n-m), G x.val := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < m then F j else G (j-m)),
    Fin.sum_univ_eq_sum_range F, Fin.sum_univ_eq_sum_range G]
  conv_lhs => arg 1; rw [← Nat.add_sub_of_le hm]
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun j hj => if_pos (mem_range.mp hj)
  · exact sum_congr rfl fun j _ => by simp

lemma truncSum {k : ℕ} (le : k ≤ n) {α : Type} [AddCommMonoid α] (F : ℕ → α) :
    (∑ x : Fin n, if x.val < k then F x.val else 0) = ∑ x : Fin k, F x.val := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then F j else 0),
    Fin.sum_univ_eq_sum_range F, ← sum_filter]
  have h : (range n).filter (fun j => j < k) = range k := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [h]

def tags (n m : ℕ) (r u : Fin t → ℕ) (i : Fin t) :=
  univ.filter fun x : Fin n => if x.val < m then x.val < r i else x.val - m < u i

lemma tagCard (hm : m ≤ n) (hr : ∀ i, r i ≤ m) (hu : ∀ i, u i ≤ n-m) (i : Fin t) :
    (tags n m r u i).card = r i + u i := by
  have l := splitSum hm (fun j => if j < r i then (1:ℕ) else 0)
    (fun j => if j < u i then (1:ℕ) else 0)
  rw [truncSum (hr i) (fun _ => 1),truncSum (hu i) (fun _ => 1)] at l
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at l
  rw [← l]
  have eq : (tags n m r u i).card = ∑ _x ∈ tags n m r u i, (1:ℕ) := by simp
  rw [eq,tags,sum_filter]
  exact sum_congr rfl fun x _ => by by_cases h : x.val < m <;> simp [h]

def bill (A : Fin t → Finset (Fin n)) (d : Fin t → ℝ) (x : Fin n) :=
  ∏ i, if x ∈ A i then (d i)⁻¹ else (1:ℝ)

def col (d : Fin t → ℝ) (u : Fin t → ℕ) (x : ℕ) :=
  ∏ i, if x < u i then (d i)⁻¹ else (1:ℝ)

lemma bill_tag (d : Fin t → ℝ) (r u : Fin t → ℕ) (m : ℕ) (x : Fin n) :
    bill (tags n m r u) d x =
      if x.val < m then col d r x.val else col d u (x.val - m) := by
  by_cases hh : x.val < m <;> simp [hh,bill,tags,col]

lemma bills (d : Fin t → ℝ) (z : ℝ) (r u : Fin t → ℕ) (hm : m ≤ n) :
    z * (∑ x, bill (tags n m r u) d x) = mass z d r m + mass z d u (n-m) := by
  simp only [bill_tag]
  rw [splitSum hm (col d r) (col d u),mul_add]
  rfl

lemma unitBill (A : Fin t → Finset (Fin n)) (hd : ∀ i, 0 < d i)
    (db : ∀ i, d i ≤ 1) (x : Fin n) : 1 ≤ bill A d x := by
  refine one_le_prod fun i _ => ?_
  split
  · exact (one_le_inv₀ (hd i)).mpr (db i)
  · exact le_rfl

lemma subBill (hm : m ≤ n) (hu : ∀ i, u i ≤ n-m) (zp : 0 < z)
    (hd : ∀ i, 0 < d i) (db : ∀ i, d i ≤ 1) (r : Fin t → ℕ) (i : Fin t) :
    mass z d u (u i) ≤ z * ∑ x ∈ tags n m r u i, bill (tags n m r u) d x := by
  unfold mass
  apply mul_le_mul_of_nonneg_left _ zp.le
  conv_rhs => arg 1; unfold tags
  rw [sum_filter]
  have q := splitSum hm (fun _ => (0:ℝ)) (fun j => if j < u i then col d u j else 0)
  rw [truncSum (hu i) (col d u),sum_const_zero,zero_add] at q
  change (∑ j : Fin (u i), col d u j.val) ≤ _
  rw [← q]
  refine sum_le_sum fun x _ => ?_
  by_cases h : x.val < m
  · simp only [if_pos h]
    split
    · exact zero_le_one.trans (unitBill _ hd db _)
    · exact le_rfl
  · simp [bill_tag,h]

lemma linearize (w : Fin t → ℝ) (nn : ∀ i, 0 ≤ w i) (S : Finset (Fin t)) :
    1 + ∑ i ∈ S, w i ≤ ∏ i ∈ S, (1 + w i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi]
    have non := sum_nonneg (s := S) fun j _ => nn j
    nlinarith only [ih,mul_nonneg non (nn i),mul_le_mul_of_nonneg_left ih (nn i)]

def fee (A B : Fin t → Finset (Fin n)) (d f : Fin t → ℝ) (x : Fin n) (i : Fin t) :=
  (if x ∈ A i then (d i*(f i)⁻¹-1)*bill A d x else 0) +
  (if x ∈ B i \ A i then (f i)⁻¹-1 else 0)

lemma atSlot (A B : Fin t → Finset (Fin n)) (sub : ∀ i, A i ⊆ B i)
    (fp : ∀ i, 0 < f i) (fd : ∀ i, f i ≤ d i) (db : ∀ i, d i ≤ 1) (x : Fin n) :
    bill A d x + ∑ i, fee A B d f x i ≤ bill B f x := by
  have hp := unitBill A (fun i => (fp i).trans_le (fd i)) db x
  let w (i : Fin t) := if x ∈ A i then d i * (f i)⁻¹ - 1 else
      if x ∈ B i then (f i)⁻¹ - 1 else 0
  have nn (i : Fin t) : 0 ≤ w i := by
    dsimp [w]
    split
    · rw [← div_eq_mul_inv]
      exact sub_nonneg.mpr ((one_le_div (fp i)).mpr (fd i))
    split
    · exact sub_nonneg.mpr ((one_le_inv₀ (fp i)).mpr ((fd i).trans (db i)))
    exact le_rfl
  have factor : (∏ i, (1+w i)) * bill A d x = bill B f x := by
    unfold bill
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have dp := (fp i).trans_le (fd i)
    dsimp only [w]
    by_cases a : x ∈ A i
    · rw [if_pos a, if_pos a, if_pos (sub i a)]
      field_simp
      <;> ring
    rw [if_neg a, if_neg a]
    split <;> ring
  rw [← factor]
  apply le_trans _ (mul_le_mul_of_nonneg_right (linearize w nn univ) (zero_le_one.trans hp))
  rw [add_mul,one_mul,sum_mul]
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  by_cases a : x ∈ A i
  · simp [fee,w,a]
  simp only [fee,mem_sdiff,a,not_false_eq_true,and_true,if_false,zero_add]
  unfold w
  rw [if_neg a]
  exact le_mul_of_one_le_right (by simpa [w,a] using nn i) hp

lemma align (A : Fin t → Finset (Fin n)) (fp : ∀ i, 0 < f i) (fb : ∀ i, f i ≤ 1)
    (zp : 0 < z) : z * ∑ x, bill A f x ≤ mass z f (fun i => (A i).card) n := by
  have lift (T : Fin t → Finset (Fin n)) :
      (∑ j, bill T f j) * (∏ i, f i) =
        ∑ j : Fin n, ∏ i, if j ∈ T i then (1 : ℝ) else f i := by
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    unfold bill
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hj : j ∈ T i
    · rw [if_pos hj,if_pos hj,inv_mul_cancel₀ (fp i).ne']
    · rw [if_neg hj,if_neg hj,one_mul]
  let C (i) := univ.filter fun j : Fin n => j.val < (A i).card
  have goal : (∑ j, bill A f j) ≤ ∑ j, bill C f j := by
    apply le_of_mul_le_mul_right _ (prod_pos (s := univ) fun i _ => fp i)
    rw [lift,lift]
    simpa only [C,mem_filter,mem_univ,true_and] using
      coloring_profile_anchor_align A f (fun i => (fp i).le) fb
  unfold mass
  apply mul_le_mul_of_nonneg_left _ zp.le
  simpa only [C,bill,mem_filter,mem_univ,true_and] using goal

end
end ColoringMove
namespace ColoringMove
open Finset ColoringDouble
variable {t n m : ℕ} {r u e : Fin t → ℕ} {z : ℝ} {d f : Fin t → ℝ}

lemma sumFee {A B : Fin t → Finset (Fin n)} (sub : ∀ i, A i ⊆ B i)
    (d f : Fin t → ℝ) (i : Fin t) :
    ∑ x, fee A B d f x i =
    (d i*(f i)⁻¹-1) * ∑ x ∈ A i, bill A d x +
      (((B i).card - (A i).card : ℕ):ℝ) * ((f i)⁻¹-1) := by
  unfold fee
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, filter_mem_eq_inter,filter_mem_eq_inter,
    univ_inter,univ_inter,← mul_sum,sum_const,nsmul_eq_mul,card_sdiff_of_subset (sub i)]

end ColoringMove

open ColoringMove ColoringDouble Finset in
theorem coloring_profile_two_list_gain {t n m : ℕ} {r u e : Fin t → ℕ} {z : ℝ}
    {d f : Fin t → ℝ} (hm : m ≤ n) (hr : ∀ i, r i ≤ m) (hu : ∀ i, u i ≤ n-m)
    (space : ∀ i, r i + u i + e i ≤ n) (zp : 0 < z)
    (fp : ∀ i, 0 < f i) (fd : ∀ i, f i ≤ d i) (db : ∀ i, d i ≤ 1) :
    mass z d r m + mass z d u (n-m) +
      (∑ i, ((d i * (f i)⁻¹ - 1)*mass z d u (u i) + (e i:ℝ)*z*((f i)⁻¹-1))) ≤
      mass z f (fun i => r i + u i + e i) n := by
  let A := tags n m r u
  have card (i) : (A i).card = r i + u i := tagCard hm hr hu i
  have extend (i) : ∃ S, A i ⊆ S ∧ S.card = r i + u i + e i := by
    apply Finset.exists_superset_card_eq
    · rw [card]
      omega
    · simpa using space i
  choose B sub size using extend
  have agg := sum_le_sum (s := univ) (fun x _ => atSlot A B sub fp fd db x)
  rw [sum_add_distrib,sum_comm (f := fun x i => fee A B d f x i)] at agg
  have aligned := align B fp (fun i => (fd i).trans (db i)) zp
  simp only [size] at aligned
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left agg zp.le).trans aligned)
  rw [mul_add, ← bills d z r u hm,mul_sum univ (fun i => ∑ x, fee A B d f x i) z]
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  rw [sumFee sub,size,card,Nat.add_sub_cancel_left,mul_add]
  have nn : 0 ≤ d i*(f i)⁻¹ - 1 := by
    rw [← div_eq_mul_inv]
    exact sub_nonneg.mpr ((one_le_div (fp i)).mpr (fd i))
  have p := subBill hm hu zp (fun i => (fp i).trans_le (fd i)) db r i
  change _ ≤ z * ∑ x ∈ A i, bill A d x at p
  exact add_le_add ((mul_le_mul_of_nonneg_left p nn).trans_eq (by ring)) (le_of_eq (by ring))
