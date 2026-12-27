import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileAnchorCost
import AFTD.Kb.Tcs.ColoringProfileRadiusValues
import AFTD.Kb.Tcs.ColoringProfileRowRecurrence
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_hitting_to_nested

Topic: information   Node: 9594e500d9ef

Provenance: original. Related work: OP-4256, IN-2886. Proposed extension of arXiv:2612.29650 Theorem 11 to arbitrary row sizes via arXiv:2612.27023 Theorem IV.13. Comparison for one row hitting all shared letters, without a size condition on that row.

If a finite list of distinct rows of size at least two covers the alphabet and some row contains every letter used by two or more rows, another such list with the same individual sizes on a possibly different alphabet has nested shared supports and no greater first independence radius.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ColoringAlign
open Finset
noncomputable section

variable {t n : ℕ}

def aligned (B : Fin t → Finset (Fin n)) (i : Fin t) : Finset (Fin n) :=
  univ.filter (fun x : Fin n => x.val < (B i).card)

def common (B : Fin t → Finset (Fin n)) (S : Finset (Fin t)) : Finset (Fin n) :=
  univ.filter (fun x => ∀ i ∈ S, x ∈ B i)

def weight (d : Fin t → ℝ) (S : Finset (Fin t)) : ℝ :=
  (∏ i ∈ S, (1 - d i)) * ∏ i ∈ Sᶜ, d i

/-- The first k positions belong to every aligned row of the intersection
when k is the size of the original intersection. -/
lemma common_le (B : Fin t → Finset (Fin n)) (S : Finset (Fin t)) :
    (common B S).card ≤ (common (aligned B) S).card := by
  let k := (common B S).card
  have hk : k ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ (common B S)
  let f : Fin k → Fin n := fun x => ⟨x.val,x.isLt.trans_le hk⟩
  have h : (univ : Finset (Fin k)).card ≤ (common (aligned B) S).card := by
    apply card_le_card_of_injOn f
    · intro x _
      change f x ∈ common (aligned B) S
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro i hi
      have sub : common B S ⊆ B i := by
        intro y hy
        exact (mem_filter.mp hy).2 i hi
      exact mem_filter.mpr ⟨mem_univ _,x.isLt.trans_le (card_le_card sub)⟩
    · intro x _ y _ e
      have he : (f x).val = (f y).val := congrArg Fin.val e
      exact Fin.ext he
  simpa only [card_univ,Fintype.card_fin] using h

lemma expansion (B : Fin t → Finset (Fin n)) (d : Fin t → ℝ) :
    (∑ x : Fin n, ∏ i : Fin t, if x ∈ B i then (1 : ℝ) else d i) =
      ∑ S : Finset (Fin t), ((common B S).card : ℝ) * weight d S := by
  have h (x : Fin n) (_ : x ∈ (univ : Finset (Fin n))) :
      (∏ i : Fin t, if x ∈ B i then (1 : ℝ) else d i) =
        ∑ S : Finset (Fin t), if ∀ i ∈ S, x ∈ B i then weight d S else 0 := by
    let f (i : Fin t) := if x ∈ B i then 1 - d i else 0
    have e : (∏ i : Fin t, if x ∈ B i then (1 : ℝ) else d i) =
        ∏ i : Fin t, (f i + d i) := by
      apply prod_congr rfl
      intro i _
      by_cases a : x ∈ B i <;> simp [f,a]
    rw [e,Fintype.prod_add]
    apply sum_congr rfl
    intro S _
    by_cases a : ∀ i ∈ S, x ∈ B i
    · rw [if_pos a,weight]
      have p : (∏ i ∈ S, f i) = ∏ i ∈ S, (1 - d i) := by
        apply prod_congr rfl
        intro i hi
        exact if_pos (a i hi)
      rw [p]
    · rw [if_neg a]
      push Not at a
      obtain ⟨i,hi,hn⟩ := a
      have p : (∏ j ∈ S, f j) = 0 := prod_eq_zero hi (show f i = 0 from if_neg hn)
      rw [p,zero_mul]
  rw [sum_congr rfl h,sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter,sum_const,nsmul_eq_mul,common]

end
end ColoringAlign

open Finset ColoringAlign in
theorem coloring_profile_anchor_align {t n : ℕ}
    (B : Fin t → Finset (Fin n)) (d : Fin t → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hb : ∀ i, d i ≤ 1) :
    (∑ x : Fin n, ∏ i : Fin t, if x ∈ B i then (1 : ℝ) else d i) ≤
      ∑ x : Fin n, ∏ i : Fin t, if x.val < (B i).card then (1 : ℝ) else d i := by
  have h : (∑ x : Fin n, ∏ i : Fin t, if x ∈ B i then (1 : ℝ) else d i) ≤
      ∑ x : Fin n, ∏ i : Fin t, if x ∈ ColoringAlign.aligned B i then (1 : ℝ) else d i := by
    rw [ColoringAlign.expansion,ColoringAlign.expansion]
    apply sum_le_sum
    intro S _
    have w : 0 ≤ ColoringAlign.weight d S := by
      unfold ColoringAlign.weight
      exact mul_nonneg (prod_nonneg fun i _ => sub_nonneg.mpr (hb i))
        (prod_nonneg fun i _ => hd i)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ColoringAlign.common_le B S)) w
  simpa only [ColoringAlign.aligned,mem_filter,mem_univ,true_and] using h

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace ColoringAnchor
open Finset
noncomputable section
variable {n t : ℕ} {A : Fin t → Finset (Fin n)} {z : ℝ}

lemma rowLimit (hz : IsGraphIndepRadius (coloring_profile_covered_graph (univ.image A)) z)
    (i : Fin t) : ((A i).card:ℝ)*z ≤ 1 := by
  obtain ⟨W,hem,_,nn,recW,_⟩ := coloring_profile_radius_values _ hz
  have hi : A i ∈ univ.image A := mem_image_of_mem A (mem_univ _)
  have e := coloring_profile_row_recurrence recW (A i) (A i) hi
  have v (x) (hx : x ∈ A i) :
      W (A i \ ((univ.image A).filter (fun J => x ∈ J)).biUnion id) = 1 := by
    have b : A i ⊆ ((univ.image A).filter (fun J => x ∈ J)).biUnion id :=
      fun _ hy => mem_biUnion.mpr ⟨A i,mem_filter.mpr ⟨hi,hx⟩,hy⟩
    rw [sdiff_eq_empty_iff_subset.mpr b,hem]
  rw [Finset.sdiff_self,hem,inter_self,sum_congr rfl v] at e
  simp only [sum_const,nsmul_eq_mul,mul_one] at e
  nlinarith only [e,nn (A i)]

lemma indexSet (S : Finset (Fin n)) :
    ∃ f : Fin S.card → Fin n, Function.Injective f ∧ univ.image f = S := by
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun i => e i,Subtype.val_injective.comp e.injective,?_⟩
  ext x
  constructor
  · intro v
    obtain ⟨j,_,rfl⟩ := mem_image.mp v
    exact (e j).property
  intro hx
  obtain ⟨j,hj⟩ := e.surjective (⟨x,hx⟩ : S)
  exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩

lemma hitTest (h : Fin t) (inj : Function.Injective A) (cov : univ.biUnion A = univ)
    (hit : ∀ i j, i ≠ j → A i ∩ A j ⊆ A h)
    (hz : IsGraphIndepRadius (coloring_profile_covered_graph (univ.image A)) z) :
    ∃ k, valid (fun i => (A i).card) k h ∧ cost (fun i => (A i).card) k h z ≤ 0 := by
  classical
  obtain ⟨f,fi,im⟩ := indexSet (A h)
  let B (i) := univ.filter fun j => f j ∈ A i
  have card (i) : (B i).card = (A i ∩ A h).card := by
    have e : (B i).image f = A i ∩ A h := by
      ext x
      conv_rhs => rw [← im]
      simp only [B,mem_image,mem_filter,mem_univ,true_and,mem_inter]
      grind
    rw [← e,card_image_of_injective _ fi]
  let d i := 1-((A i \ A h).card:ℝ)*z
  have nn (i) : 0 ≤ d i := by
    have le : ((A i \ A h).card:ℝ) ≤ (A i).card := by
      exact_mod_cast (card_le_card (sdiff_subset (s:=A i) (t:=A h)))
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right le hz.1.le).trans (rowLimit hz i))
  have ub (i) : d i ≤ 1 := sub_le_self _ (mul_nonneg (by positivity) hz.1.le)
  refine ⟨fun i => (B i).card,⟨by simp only [card,inter_self],fun i => ?_,fun i => ?_⟩,?_⟩
  · simp only [card]; exact card_le_card inter_subset_right
  · simp only [card]; exact card_le_card inter_subset_left
  have cm (i) : (A i).card - (B i).card = (A i \ A h).card := by
    rw [card]
    have := card_sdiff_add_card_inter (A i) (A h)
    omega
  have eq := coloring_profile_anchor_eval A h inj cov hit z
  dsimp only at eq
  rw [hz.2.1] at eq
  let g x := ∏ i, if x ∈ A i then (1:ℝ) else d i
  have sm : ∑ x ∈ A h, g x = ∑ x : Fin (A h).card, ∏ i, if x ∈ B i then (1:ℝ) else d i := by
    conv_lhs => rw [← im, sum_image fi.injOn]
    simp [g,B]
  change 0 = (∏ i, d i) - z * ∑ x ∈ A h, g x at eq
  rw [sm] at eq
  have bound := mul_le_mul_of_nonneg_left (coloring_profile_anchor_align B d nn ub) hz.1.le
  simp only [cost, cm]
  exact (sub_le_sub_left bound (∏ i, d i)).trans eq.ge

end
end ColoringAnchor

open Finset ColoringAnchor in
theorem coloring_profile_hitting_to_nested {t n : ℕ} (A : Fin t → Finset (Fin n))
    (h : Fin t) (inj : Function.Injective A) (size : ∀ i, 2 ≤ (A i).card)
    (cov : univ.biUnion A = univ) (hit : ∀ i j, i ≠ j → A i ∩ A j ⊆ A h)
    {z : ℝ} (hz : IsGraphIndepRadius (coloring_profile_covered_graph (univ.image A)) z) :
    ∃ (q : ℕ) (D : Fin t → Finset (Fin q)) (r : ℝ),
      Function.Injective D ∧ (∀ i, (D i).card = (A i).card) ∧ univ.biUnion D = univ ∧
      IsGraphIndepRadius (coloring_profile_covered_graph (univ.image D)) r ∧
      (let B := fun x : Fin q => univ.filter (fun i : Fin t => x ∈ D i)
       ∀ x y, 2 ≤ (B x).card → 2 ≤ (B y).card → B x ⊆ B y ∨ B y ⊆ B x) ∧ r ≤ z := by
  obtain ⟨k,v,b⟩ := ColoringAnchor.hitTest h inj cov hit hz
  exact coloring_profile_anchor_cost size hz.1 (ColoringAnchor.rowLimit hz) v b
