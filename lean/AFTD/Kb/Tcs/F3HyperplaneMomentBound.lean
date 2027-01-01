import AFTD.Prelude
import AFTD.Kb.Tcs.F3DefectSum
import AFTD.Kb.Tcs.F3LineCount
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.F3Defect
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# f3_hyperplane_moment_bound

Topic: combinatorics   Node: edf7191d9fbb

Provenance: helper lemma. AFTD proof of OP-4857, arXiv:2612.49715, Conjecture 1.1.

For a set S of m points in ternary dimension n+1, write P for the ambient size and T for m plus six times its line count. Some level of a nonzero linear functional contains a points of S with 2PT + Pm² ≤ 3am(P−m) + 3m³.
-/

namespace TriF
open Finset
abbrev V (n : ℕ) := Fin n → ZMod 3
variable {n : ℕ}
def tr (A B C : Finset (V n)) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, if x + y + z = 0 then 1 else 0
def wt (A : Finset (V n)) : ℕ := tr A A A
def dot (v x : V n) : ZMod 3 := ∑ i, v i * x i
def fiber (S : Finset (V n)) (v : V n) (i : ZMod 3) : Finset (V n) :=
  S.filter fun x => dot v x = i

theorem cap (k : ℕ) : (univ : Finset (V k)).card = 3^k := by
  simp [V, ZMod.card]

theorem card_cap (A : Finset (V n)) : A.card ≤ 3^n :=
  (card_le_card (subset_univ A)).trans_eq (cap n)

theorem dot_add (v x y : V n) : dot v (x+y) = dot v x + dot v y := by
  simp [dot, mul_add, sum_add_distrib]

theorem tr_swap (A B C : Finset (V n)) : tr A B C = tr B A C := by
  unfold tr
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [add_comm x y]

theorem tr_rot (A B C : Finset (V n)) : tr A B C = tr B C A := by
  unfold tr
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  rw [add_assoc, add_comm x (y + z)]

theorem tr_union {A B : Finset (V n)} (C D : Finset (V n)) (h : Disjoint A B) :
    tr (A ∪ B) C D = tr A C D + tr B C D := by
  unfold tr
  rw [Finset.sum_union h]

theorem tr_union_mid {A B : Finset (V n)} (C D : Finset (V n)) (h : Disjoint A B) :
    tr C (A ∪ B) D = tr C A D + tr C B D := by
  rw [tr_swap C (A ∪ B) D, tr_union C D h, tr_swap A C D, tr_swap B C D]

theorem tr_union_right {A B : Finset (V n)} (C D : Finset (V n)) (h : Disjoint A B) :
    tr C D (A ∪ B) = tr C D A + tr C D B := by
  rw [← tr_rot (A ∪ B) C D, tr_union C D h, tr_rot A C D, tr_rot B C D]

theorem tr_completion (x y : V n) (C : Finset (V n)) :
    (∑ z ∈ C, if x + y + z = 0 then (1 : ℕ) else 0) =
    if -(x + y) ∈ C then 1 else 0 := by
  have he (z : V n) : x + y + z = 0 ↔ -(x + y) = z := by
    constructor
    · intro hz
      exact (eq_neg_of_add_eq_zero_right hz).symm
    · rintro rfl
      exact add_neg_cancel _
  simp only [he, Finset.sum_ite_eq]

theorem tr_full (A B : Finset (V n)) : tr A B univ = A.card * B.card := by
  unfold tr
  simp only [tr_completion, Finset.mem_univ, if_true, Finset.sum_const, smul_eq_mul, mul_one]

theorem tr_mono_left {A B : Finset (V n)} (h : A ⊆ B) (C D : Finset (V n)) :
    tr A C D ≤ tr B C D := by
  unfold tr
  exact Finset.sum_le_sum_of_subset h

theorem tr_le (A B C : Finset (V n)) : tr A B C ≤ A.card * B.card := by
  rw [← tr_full A B, ← tr_rot C A B, ← tr_rot univ A B]
  exact tr_mono_left (Finset.subset_univ C) A B

theorem wt_mono {A B : Finset (V n)} (h : A ⊆ B) : wt A ≤ wt B := by
  calc
    wt A ≤ tr B A A := tr_mono_left h A A
    _ = tr A A B := tr_rot B A A
    _ ≤ tr B A B := tr_mono_left h A B
    _ = tr A B B := tr_rot B A B
    _ ≤ wt B := tr_mono_left h B B

theorem wt_lines (A : Finset (V n)) : wt A = A.card + 6 * f3_line_count A := by
  have hd : wt A + (∑ x ∈ A, f3_defect A x) = A.card * A.card := by
    unfold wt tr
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_const_nat
    intro x _
    simp only [tr_completion]
    simp only [Finset.sum_boole, Nat.cast_id]
    exact Finset.card_filter_add_card_filter_not (s := A) (fun y => -(x + y) ∈ A)
  suffices wt A + (∑ x ∈ A, f3_defect A x) = A.card + 6 * f3_line_count A + (∑ x ∈ A, f3_defect A x) from Nat.add_right_cancel this
  rw [hd, ← f3_defect_sum A]
  ac_rfl

private def mom_g (a : ZMod 3) : ℤ := if a = 0 then 2 else -1

private lemma mom_three (f : ZMod 3 → ℤ) :
    (∑ i, f i) = f 0 + f 1 + f 2 := by
  rw [show (univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
    sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
    sum_singleton, add_assoc]

private lemma mom_center (a : ZMod 3) : (∑ i, mom_g (a-i)) = 0 := by
  rw [mom_three]
  revert a
  decide

private lemma mom_pair (a b : ZMod 3) :
    (∑ i, mom_g (a-i) * mom_g (b-i)) = 3 * mom_g (a-b) := by
  rw [mom_three]
  revert a b
  decide

private lemma mom_triple (a b c : ZMod 3) :
    (∑ i, mom_g (a-i) * mom_g (b-i) * mom_g (c-i)) = 3 * mom_g (a+b+c) := by
  rw [mom_three]
  revert a b c
  decide

private lemma mom_dot_left (v w x : V n) :
    dot (v+w) x = dot v x + dot w x := by
  simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]

private lemma mom_orth (x : V n) :
    (∑ v : V n, mom_g (dot v x)) = if x = 0 then 2 * (3 : ℤ)^n else 0 := by
  by_cases hx : x = 0
  · subst x
    rw [if_pos rfl]
    have h (v : V n) : mom_g (dot v 0) = 2 := by simp [dot, mom_g]
    simp only [h, sum_const, nsmul_eq_mul, cap, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [if_neg hx]
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hh
    exact hx (funext hh)
  let e : V n := fun j => if j = i then (x i)⁻¹ else 0
  have he : dot e x = 1 := by
    simp [e, dot, ite_mul, hi]
  have shift (w : V n) :
      (∑ v : V n, mom_g (dot v x + dot w x)) = ∑ v : V n, mom_g (dot v x) := by
    simpa only [Equiv.coe_addRight, mom_dot_left] using
      Equiv.sum_comp (Equiv.addRight w) (fun v : V n => mom_g (dot v x))
  have h₁ := shift e
  have h₂ := shift (e+e)
  rw [he] at h₁
  rw [mom_dot_left, he] at h₂
  have hz : ∀ a : ZMod 3, mom_g a + mom_g (a+1) + mom_g (a+(1+1)) = 0 := by decide
  have hs := Finset.sum_eq_zero (s := (univ : Finset (V n)))
    (f := fun v => mom_g (dot v x) + mom_g (dot v x+1) + mom_g (dot v x+(1+1)))
    (fun v _ => hz (dot v x))
  rw [sum_add_distrib, sum_add_distrib, h₁, h₂] at hs
  omega

private def mom_u (S : Finset (V n)) (v : V n) (i : ZMod 3) : ℤ :=
  ∑ x ∈ S, mom_g (dot v x - i)

private lemma mom_count (S : Finset (V n)) (v : V n) (i : ZMod 3) :
    mom_u S v i = 3 * ((fiber S v i).card : ℤ) - S.card := by
  have h (x : V n) :
      mom_g (dot v x - i) = 3 * (if dot v x = i then (1 : ℤ) else 0) - 1 := by
    by_cases he : dot v x = i <;> simp [mom_g, sub_eq_zero, he]
  unfold mom_u
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
  simp [fiber]

private lemma mom_square_exp (S : Finset (V n)) (v : V n) (i : ZMod 3) :
    (mom_u S v i)^2 = ∑ x ∈ S, ∑ y ∈ S, mom_g (dot v x-i) * mom_g (dot v y-i) := by
  rw [sq, mom_u, Finset.sum_mul_sum]

private lemma mom_second (S : Finset (V n)) (v : V n) :
    (∑ i, (mom_u S v i)^2) = ∑ x ∈ S, ∑ y ∈ S, 3 * mom_g (dot v (x-y)) := by
  simp_rw [mom_square_exp]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have hd : dot v (x-y) = dot v x - dot v y := by
    simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]
  rw [hd, mom_pair]

private lemma mom_third (S : Finset (V n)) (v : V n) :
    (∑ i, (mom_u S v i)^3) =
      ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, 3 * mom_g (dot v (x+y+z)) := by
  have e (i : ZMod 3) : (mom_u S v i)^3 =
      ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S,
        mom_g (dot v x-i) * mom_g (dot v y-i) * mom_g (dot v z-i) := by
    rw [pow_succ, mom_square_exp, mom_u, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul_sum]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [dot_add, dot_add, mom_triple]

private lemma mom_all_two (S : Finset (V n)) :
    (∑ v : V n, ∑ i, (mom_u S v i)^2) = 6 * (3 : ℤ)^n * S.card := by
  simp_rw [mom_second]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ S, 6 * (3 : ℤ)^n := by
      refine sum_congr rfl fun x hx => ?_
      rw [sum_comm, sum_eq_single x]
      · rw [← mul_sum, sub_self, mom_orth, if_pos rfl]
        ring
      · intro y _ hy
        rw [← mul_sum, mom_orth, if_neg (sub_ne_zero.mpr hy.symm), mul_zero]
      · exact fun h => (h hx).elim
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

private lemma mom_all_three (S : Finset (V n)) :
    (∑ v : V n, ∑ i, (mom_u S v i)^3) = 6 * (3 : ℤ)^n * wt S := by
  simp_rw [mom_third]
  rw [sum_comm, wt, tr, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_sum, mom_orth]
  by_cases h : x+y+z = 0 <;> simp [h]
  ring

private lemma mom_zero_two (S : Finset (V n)) :
    (∑ i, (mom_u S 0 i)^2) = 6 * (S.card : ℤ)^2 := by
  rw [mom_second]
  simp [dot, mom_g]
  ring

private lemma mom_zero_three (S : Finset (V n)) :
    (∑ i, (mom_u S 0 i)^3) = 6 * (S.card : ℤ)^3 := by
  rw [mom_third]
  simp [dot, mom_g]
  ring

private lemma mom_numeric (a b c M : ℤ) (hs : a + b + c = 0)
    (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) :
    2 * (a^3+b^3+c^3) ≤ M * (a^2+b^2+c^2) := by
  have h (x y z : ℤ) (hz : x+y+z = 0) (hx : 0 ≤ x) (hm : x ≤ M) :
      2 * (x^3+y^3+z^3) ≤ M * (x^2+y^2+z^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ x^2+y^2+z^2))
    have he : z = -x-y := by omega
    subst z
    linarith only [mul_nonneg hx (sq_nonneg (y-(-x-y)))]
  rcases (show 0 ≤ a ∨ 0 ≤ b ∨ 0 ≤ c by omega) with h₀|h₁|h₂
  · exact h a b c hs h₀ ha
  · linarith only [h b a c (by omega) h₁ hb]
  · linarith only [h c a b (by omega) h₂ hc]

private lemma mom_bounded (S : Finset (V n)) (v : V n) (a : ℕ)
    (bound : ∀ i, (fiber S v i).card ≤ a) :
    2 * (∑ i, (mom_u S v i)^3) ≤
      (3 * (a : ℤ) - S.card) * (∑ i, (mom_u S v i)^2) := by
  have hz : (∑ i, mom_u S v i) = 0 := by
    unfold mom_u
    rw [sum_comm]
    exact sum_eq_zero fun x _ => mom_center _
  have hu (i : ZMod 3) : mom_u S v i ≤ 3 * (a : ℤ) - S.card := by
    rw [mom_count]
    have := bound i
    omega
  rw [mom_three] at hz
  rw [mom_three, mom_three]
  exact mom_numeric _ _ _ _ hz (hu 0) (hu 1) (hu 2)

theorem large_fiber_aux (S : Finset (V (n+1))) :
    ∃ (v : V (n+1)) (i : ZMod 3), v ≠ 0 ∧
      2 * 3^(n+1) * wt S + 3^(n+1) * S.card^2 ≤
      3 * (fiber S v i).card * S.card * (3^(n+1) - S.card) + 3*S.card^3 := by
  let D := (univ : Finset (V (n+1))).erase 0
  have ne : D.Nonempty := by
    refine ⟨(fun _ => 1), mem_erase.mpr ⟨?_,mem_univ _⟩⟩
    intro he
    exact one_ne_zero (congrFun he 0)
  obtain ⟨⟨v,i⟩,hvi,hmax⟩ := Finset.exists_max_image
    (D ×ˢ (univ : Finset (ZMod 3))) (fun p => (fiber S p.1 p.2).card)
    (ne.product univ_nonempty)
  refine ⟨v,i,(mem_erase.mp (mem_product.mp hvi).1).1,?_⟩
  have hl (w : V (n+1)) (hw : w ∈ D) :
      2 * (∑ j, (mom_u S w j)^3) ≤
        (3 * ((fiber S v i).card : ℤ) - S.card) * (∑ j, (mom_u S w j)^2) :=
    mom_bounded S w _ (fun j => hmax (w,j) (mem_product.mpr ⟨hw,mem_univ j⟩))
  have total := Finset.sum_le_sum hl
  have h₂ := Finset.sum_erase_add (univ : Finset (V (n+1)))
    (fun w => ∑ j, (mom_u S w j)^2) (mem_univ 0)
  have h₃ := Finset.sum_erase_add (univ : Finset (V (n+1)))
    (fun w => ∑ j, (mom_u S w j)^3) (mem_univ 0)
  rw [mom_zero_two, mom_all_two] at h₂
  rw [mom_zero_three, mom_all_three] at h₃
  unfold D at total
  rw [← mul_sum, ← mul_sum, eq_sub_iff_add_eq.mpr h₂, eq_sub_iff_add_eq.mpr h₃] at total
  have sz : S.card ≤ 3^(n+1) := (card_le_card (subset_univ S)).trans_eq (cap _)
  zify [sz]
  linarith only [total]

end TriF

theorem f3_hyperplane_moment_bound {n : ℕ} (S : Finset (Fin (n+1) → ZMod 3)) :
    ∃ (v : Fin (n+1) → ZMod 3) (i : ZMod 3), v ≠ 0 ∧
      2 * 3^(n+1) * (S.card + 6 * f3_line_count S) + 3^(n+1) * S.card^2 ≤
      3 * (S.filter fun x => ∑ j, v j * x j = i).card * S.card * (3^(n+1) - S.card) +
        3 * S.card^3 := by
  rw [← TriF.wt_lines]
  exact TriF.large_fiber_aux S
