import AFTD.Prelude
import AFTD.Kb.Tcs.G

/-!
# coloring_profile_repeated_incidence

Topic: information   Node: c79f6db20a33

Provenance: helper lemma. Scalar certificate for coloring_profile_shared_budget toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

Let A be a subset of Fin q and let B assign each letter a finite set of row indices. Fix z>0 and a set U of b≥2 rows. Give each row and each ordered pair of distinct rows weight z times the count of letters of A supported on that row or containing both rows, respectively. Then z|A| minus the sum of the row weights in U plus 1/b times the sum of the ordered pair weights in U is at most z times the number of letters of A whose support is disjoint from U.
-/

namespace ColoringPairs
open Finset

lemma off_card {ι : Type} (S : Finset ι) :
    ((S.offDiag.card : ℕ) : ℝ) = (S.card : ℝ)*(S.card-1 : ℝ) := by
  have hh : S.card ≤ S.card*S.card := by
    rcases Nat.eq_zero_or_pos S.card with h|h
    · rw [h]
    exact Nat.le_mul_of_pos_right _ h
  rw [offDiag_card,Nat.cast_sub hh,Nat.cast_mul]
  ring

lemma off_sum {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ) :
    (∑ p ∈ S.offDiag, f p.1) = ((S.card : ℝ)-1) * ∑ i ∈ S, f i := by
  have he : (∑ p ∈ S ×ˢ S, f p.1) = (S.card : ℝ)*∑ i ∈ S, f i := by
    rw [sum_product]
    simp only [sum_const,nsmul_eq_mul,mul_sum]
  rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag S),sum_diag] at he
  linarith only [he]

lemma count {q : ℕ} {ι : Type} [DecidableEq ι]
    (A : Finset (Fin q)) (B : Fin q → Finset ι) (U : Finset ι) (z : ℝ) :
    (∑ i ∈ U, ((A.filter (fun x => i ∈ B x)).card : ℝ)*z) =
      ∑ x ∈ A, ((U ∩ B x).card : ℝ)*z := by
  rw [← sum_mul, ← sum_mul]
  congr 1
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [show U ∩ B x = U.filter (fun i => i ∈ B x) by ext; simp]
  simp [card_filter]

lemma spend {q : ℕ} {ι : Type} [DecidableEq ι]
    (A : Finset (Fin q)) (B : Fin q → Finset ι) (U : Finset ι)
    (hb : ∀ x ∈ A, B x ⊆ U) {z : ℝ} (hz : 0 < z) :
    (∑ x ∈ A, z * ∑ i ∈ B x, (((A.filter (fun y => i ∈ B y)).card : ℝ)*z)⁻¹) ≤ U.card := by
  let v (i : ι) := (((A.filter (fun y => i ∈ B y)).card : ℝ)*z)⁻¹
  have he (x) (hx : x ∈ A) :
      (∑ i ∈ B x, v i) = ∑ i ∈ U, if i ∈ B x then v i else 0 := by
    rw [← sum_filter]
    have he : U.filter (fun i => i ∈ B x) = B x := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp (fun hi => hb x hx hi))
    rw [he]
  change (∑ x ∈ A, z * ∑ i ∈ B x, v i) ≤ _
  rw [← mul_sum,sum_congr rfl he,sum_comm,mul_sum]
  refine (sum_le_sum (g := fun _ => (1 : ℝ)) ?_).trans (by simp)
  intro i hi
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  let C := A.filter (fun y => i ∈ B y)
  change z * (C.card * ((C.card : ℝ)*z)⁻¹) ≤ 1
  rw [← mul_assoc,mul_comm z]
  by_cases hc : C.card = 0
  · simp [hc]
  exact (mul_inv_cancel₀ (by positivity : (C.card : ℝ)*z ≠ 0)).le

end ColoringPairs

open Finset in
theorem coloring_profile_repeated_incidence
    {q : ℕ} {ι : Type} [DecidableEq ι]
    (A : Finset (Fin q)) (B : Fin q → Finset ι) (U : Finset ι)
    (hu : 2 ≤ U.card) {z : ℝ} (hz : 0 < z) :
    let R (i : ι) := ((A.filter (fun x => i ∈ B x)).card : ℝ)*z
    let P (p : ι × ι) := ((A.filter (fun x => p ∈ (B x).offDiag)).card : ℝ)*z
    (A.card : ℝ)*z - (∑ i ∈ U, R i) + (∑ p ∈ U.offDiag, P p) / U.card ≤
      ((A.filter (fun x => Disjoint U (B x))).card : ℝ)*z := by
  classical
  intro R P
  have hu' : (0 : ℝ) < U.card := by positivity
  have hp : (∑ p ∈ U.offDiag, P p) =
      ∑ x ∈ A, ((U ∩ B x).card : ℝ)*((U ∩ B x).card-1 : ℝ)*z := by
    unfold P
    rw [ColoringPairs.count A (fun x => (B x).offDiag) _ z]
    apply sum_congr rfl
    intro x _
    rw [← offDiag_inter,ColoringPairs.off_card]
  have he : ((A.filter (fun x => Disjoint U (B x))).card : ℝ)*z =
      ∑ x ∈ A, if Disjoint U (B x) then z else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [hp,he]
  unfold R
  rw [ColoringPairs.count,show (A.card : ℝ)*z = ∑ _ ∈ A, z by simp,← sum_sub_distrib,
    sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  split
  next h =>
    rw [disjoint_iff_inter_eq_empty.mp h]
    simp
  next h =>
    have h1 : (1 : ℝ) ≤ (U ∩ B x).card := by
      exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr
        (mt disjoint_iff_inter_eq_empty.mpr h)) : 0 < (U ∩ B x).card)
    have h2 : ((U ∩ B x).card : ℝ) ≤ U.card := by exact_mod_cast card_le_card inter_subset_left
    rw [← le_sub_iff_add_le',div_le_iff₀ hu']
    linarith only [mul_le_mul_of_nonneg_right h2 (mul_nonneg (sub_nonneg.mpr h1) hz.le)]
