import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UnitRankColorPairs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rank_pair_pinned_cell_obstruction

Topic: social_choice   Node: 307082fa8864

Provenance: original. Related work: IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Experiments 101067, 101071, 101075. Compare arXiv:2608.01442 Theorem 1.7 and Proposition 5.4, https://arxiv.org/pdf/2608.01442#page=15. An obstruction to fractional completion with a single prescribed cell.

For any m and rank r in Fin (m+1) with r at least 3 and r+3 at most m, four assertions hold for the target list 1,2,4,...,2m−2,2m−1. First target is strictly increasing. Second, two permutations A,B of Fin (m+1) realize target as the sum of their values in every row. Third there is a real matrix W satisfying Half r W, meaning a doubly stochastic matrix supported on the required antidiagonals with sums one there, entries 0, 1/2 or 1, and W r r equal to one. Fourth there are no permutations A,B realizing all targets and satisfying A r=r and B r=r.
-/

open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace RankPin

def target {m : ℕ} (i : Fin (m+1)) : ℕ :=
  if i.val = 0 then 1 else if i.val = m then 2*m-1 else 2*i.val

private lemma increasing (m : ℕ) (hm : 2 ≤ m) : StrictMono (target (m:=m)) := by
  intro i j hij
  unfold target
  split_ifs <;> omega

private lemma edgeSum {m : ℕ} (hm : 2 ≤ m) (i : Fin (m+1)) :
    i.val-1 + min (i.val+1) m = target i := by
  unfold target
  split_ifs <;> omega

private lemma stock {R : Type} [CommRing R] (m : ℕ) (f : ℕ → R) :
    (∑ i : Fin (m+1), (f (i.val-1) + f (min (i.val+1) m))) =
      2 * ∑ i : Fin (m+1), f i.val := by
  have lo : (∑ i : Fin (m+1), f (i.val-1)) = f 0 + ∑ i : Fin m, f i.val := by
    rw [Fin.sum_univ_succ]
    simp
  have hi : (∑ i : Fin (m+1), f (min (i.val+1) m)) =
      (∑ i : Fin m, f (i.val+1)) + f m := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine sum_congr rfl (fun i _ => ?_)
      rw [Fin.val_castSucc, min_eq_left (by omega)]
    · simp
  have a : (∑ i : Fin (m+1), f i.val) = (∑ i : Fin m, f i.val) + f m := by
    rw [Fin.sum_univ_castSucc]; rfl
  have b : (∑ i : Fin (m+1), f i.val) = f 0 + ∑ i : Fin m, f (i.val+1) := by
    rw [Fin.sum_univ_succ]; rfl
  rw [sum_add_distrib,lo,hi,two_mul]
  linear_combination -a - b

private lemma ordinary (m : ℕ) (hm : 2 ≤ m) :
    ∃ A B : Equiv.Perm (Fin (m+1)), ∀ i, (A i).val + (B i).val = target i := by
  let M (i : Fin (m+1)) : Fin 2 → ℕ := ![i.val-1,min (i.val+1) m]
  have pool (f : ℕ → ℤ) : (∑ i, ∑ v, f (M i v)) = 2 * ∑ i : Fin (m+1), f i.val := by
    simp only [Fin.sum_univ_two]
    exact stock m f
  obtain ⟨C,P,e⟩ := unit_rank_color_pairs (m+1) M pool
  refine ⟨P 0,P 1,fun i => ?_⟩
  have a := Equiv.sum_comp (C i) (M i)
  rw [Fin.sum_univ_two,Fin.sum_univ_two,e,e] at a
  exact a.trans (edgeSum hm i)

private lemma prefixGap {m : ℕ} (r : Fin (m+1)) (P : Equiv.Perm (Fin (m+1)))
    (fixed : P r = r) :
    (∑ i ∈ Iio r, (P i).val) = (∑ i ∈ Iio r, i.val) ∨
    (∑ i ∈ Iio r, i.val) + 2 ≤ ∑ i ∈ Iio r, (P i).val := by
  let I := Iio r
  let J := I.image P
  have hc : J.card = I.card := card_image_of_injective _ P.injective
  have ec : (J \ I).card = (I \ J).card := card_sdiff_eq_card_sdiff_iff.mpr hc
  have sj : (∑ i ∈ I, (P i).val) = ∑ j ∈ J, j.val :=
    (sum_image (f:=fun j : Fin (m+1) => j.val) P.injective.injOn).symm
  have lo : (∑ i ∈ I \ J, i.val) + (I \ J).card ≤ (I \ J).card * r.val := by
    have e : (∑ i ∈ I \ J, (i.val+1)) ≤ ∑ _i ∈ I \ J, r.val := by
      refine sum_le_sum (fun i hi => ?_)
      exact mem_Iio.mp (mem_sdiff.mp hi).1
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using e
  have hi : (J \ I).card * r.val + (J \ I).card ≤ ∑ j ∈ J \ I, j.val := by
    have e : (∑ _j ∈ J \ I, (r.val+1)) ≤ ∑ j ∈ J \ I, j.val := by
      refine sum_le_sum (fun j hj => ?_)
      obtain ⟨hj,notin⟩ := mem_sdiff.mp hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      have lt : i < r := mem_Iio.mp hi
      have ne : P i ≠ r := fun e => lt.ne (P.injective (e.trans fixed.symm))
      have nlt : ¬ P i < r := fun h => notin (mem_Iio.mpr h)
      omega
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_add,mul_one] using e
  have ai := sum_inter_add_sum_sdiff I J (fun i => i.val)
  have aj := sum_inter_add_sum_sdiff J I (fun i => i.val)
  rw [inter_comm] at aj
  change (∑ i ∈ I, (P i).val) = (∑ i ∈ I, i.val) ∨
    (∑ i ∈ I, i.val) + 2 ≤ ∑ i ∈ I, (P i).val
  rw [sj]
  by_cases z : (I \ J).card = 0
  · left
    rw [card_eq_zero.mp z,sum_empty,add_zero] at ai
    rw [card_eq_zero.mp (ec.trans z),sum_empty,add_zero] at aj
    exact aj.symm.trans ai
  · right
    rw [ec] at hi
    omega

private lemma obstruction {m : ℕ} (r : Fin (m+1)) (hr : 0 < r.val) :
    ¬∃ A B : Equiv.Perm (Fin (m+1)), A r = r ∧ B r = r ∧
      ∀ i, (A i).val + (B i).val = target i := by
  rintro ⟨A,B,ha,hb,s⟩
  have pre : (∑ i ∈ Iio r, target i) = 2 * (∑ i ∈ Iio r, i.val) + 1 := by
    have vz : (0 : Fin (m+1)).val = 0 := rfl
    have zero : (0 : Fin (m+1)) ∈ Iio r := mem_Iio.mpr hr
    trans ∑ i ∈ Iio r, (2*i.val + if i = 0 then 1 else 0)
    · refine sum_congr rfl (fun i hi => ?_)
      have := mem_Iio.mp hi
      unfold target
      split_ifs <;> omega
    rw [sum_add_distrib,← mul_sum,sum_ite_eq',if_pos zero]
  have z := sum_congr (s₁:=Iio r) rfl (fun i _ => s i)
  rw [sum_add_distrib,pre] at z
  have ga := prefixGap r A ha
  have gb := prefixGap r B hb
  omega

private def slots {m : ℕ} (z : ℕ) (i : Fin (m+1)) : Fin 2 → ℕ × ℕ :=
  if i.val = z+1 then ![(z+1,z+1),(z,z+2)]
  else if i.val = z+2 then ![(z+2,z+2),(z+4,z)]
  else if i.val = z+3 then ![(z+3,z+3),(z+3,z+3)]
  else if i.val = z+4 then ![(z+4,z+4),(z+2,z+6)]
  else if i.val = z+5 then ![(z+5,z+5),(z+6,z+4)]
  else ![(i.val-1,min (i.val+1) m),(min (i.val+1) m,i.val-1)]

private lemma slotVals {m z : ℕ} (hz : z+6 ≤ m) (i : Fin (m+1)) (c : Fin 2) :
    (slots z i c).1 ≤ m ∧ (slots z i c).2 ≤ m ∧
    (slots z i c).1 + (slots z i c).2 = target i := by
  have vz : (0 : Fin (m+1)).val = 0 := rfl
  fin_cases c <;> unfold slots <;> split_ifs <;>
    simp [target] <;> split_ifs <;> omega

private lemma localSum {m z : ℕ} (hz : z+6 ≤ m) (g : Fin (m+1) → ℝ)
    (vanish : ∀ i, i.val ≤ z ∨ z+6 ≤ i.val → g i = 0) :
    (∑ i, g i) =
      g ⟨z+1,by omega⟩ + g ⟨z+2,by omega⟩ + g ⟨z+3,by omega⟩ +
      g ⟨z+4,by omega⟩ + g ⟨z+5,by omega⟩ := by
  let w : Fin 5 → Fin (m+1) := fun j => ⟨z+(j.val+1),by omega⟩
  have inj : Function.Injective w := by
    intro i j e
    have a : z+(i.val+1) = z+(j.val+1) := congrArg Fin.val e
    omega
  trans ∑ i ∈ univ.image w, g i
  · symm
    refine sum_subset (subset_univ _) (fun i _ hi => vanish i ?_)
    by_contra! h
    exact hi (mem_image.mpr ⟨⟨i.val-z-1,by omega⟩,mem_univ _,Fin.ext (by
      simp only [w]; omega)⟩)
  rw [sum_image inj.injOn,Fin.sum_univ_five]
  rfl

private lemma slotsStock {m z : ℕ} (hz : z+6 ≤ m) (f : ℕ → ℝ) (p : ℕ × ℕ → ℕ)
    (side : p = Prod.fst ∨ p = Prod.snd) :
    (∑ i : Fin (m+1), ∑ c, f (p (slots z i c))) = 2 * ∑ i : Fin (m+1), f i.val := by
  let d (i : Fin (m+1)) := (∑ c, f (p (slots z i c))) -
    (f (i.val-1) + f (min (i.val+1) m))
  have van (i) (hi : i.val ≤ z ∨ z+6 ≤ i.val) : d i = 0 := by
    have e : slots z i = ![(i.val-1,min (i.val+1) m),(min (i.val+1) m,i.val-1)] := by
      unfold slots; split_ifs <;> first | rfl | omega
    unfold d
    rw [Fin.sum_univ_two,e]
    rcases side with rfl | rfl <;> simp [add_comm]
  have eq : (∑ i, d i) = 0 := by
    rw [localSum hz d van]
    have u1 : min (z+1+1) m = z+2 := by omega
    have u2 : min (z+2+1) m = z+3 := by omega
    have u3 : min (z+3+1) m = z+4 := by omega
    have u4 : min (z+4+1) m = z+5 := by omega
    have u5 : min (z+5+1) m = z+6 := by omega
    have l1 : z+1-1 = z := by omega
    have l2 : z+2-1 = z+1 := by omega
    have l3 : z+3-1 = z+2 := by omega
    have l4 : z+4-1 = z+3 := by omega
    have l5 : z+5-1 = z+4 := by omega
    rcases side with rfl | rfl <;>
      simp [d,slots,Fin.sum_univ_two,u1,u2,u3,u4,u5,l1,l2,l3,l4,l5] <;> ring
  unfold d at eq
  rw [sum_sub_distrib,stock m f] at eq
  exact sub_eq_zero.mp eq

private lemma rotateSum {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J → K → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ j, ∑ k, ∑ i, f i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

def Half {m : ℕ} (r : Fin (m+1)) (W : Fin (m+1) → Fin (m+1) → ℝ) : Prop :=
  W r r = 1 ∧
  (∀ i j, W i j = 0 ∨ W i j = 1/2 ∨ W i j = 1) ∧
  (∀ i, ∑ j, W i j = 1) ∧
  (∀ j, ∑ i, W i j = 1) ∧
  (∀ k : Fin (m+1), (∑ i, ∑ j, if i.val + j.val = target k then W i j else 0) = 1) ∧
  ∀ i j, (∀ k : Fin (m+1), i.val + j.val ≠ target k) → W i j = 0

private lemma halfOfSlots {m : ℕ} (hm : 2 ≤ m) (r : Fin (m+1))
    (X Y : Fin (m+1) → Fin 2 → Fin (m+1))
    (sums : ∀ i c, (X i c).val + (Y i c).val = target i)
    (pin : ∀ c, X r c = r ∧ Y r c = r)
    (xs : ∀ a, (∑ i, ∑ c, if X i c = a then (1/2 : ℝ) else 0) = 1)
    (ys : ∀ b, (∑ i, ∑ c, if Y i c = b then (1/2 : ℝ) else 0) = 1) :
    ∃ W, Half r W := by
  let atom (a b i : Fin (m+1)) (c : Fin 2) : ℝ :=
    if X i c = a ∧ Y i c = b then 1/2 else 0
  let W (a b : Fin (m+1)) := ∑ i, ∑ c, atom a b i c
  have zero (a b i : Fin (m+1)) (ne : a.val + b.val ≠ target i) :
      (∑ c, atom a b i c) = 0 := by
    refine sum_eq_zero (fun c _ => if_neg ?_)
    rintro ⟨h,j⟩
    exact ne (by rw [← h,← j,sums])
  have one (a b k : Fin (m+1)) (e : a.val + b.val = target k) :
      W a b = ∑ c, atom a b k c := by
    refine sum_eq_single_of_mem k (mem_univ _) (fun i _ hi => zero a b i ?_)
    intro h
    exact hi ((increasing m hm).injective (h.symm.trans e))
  have off (a b : Fin (m+1)) (h : ∀ k : Fin (m+1), a.val + b.val ≠ target k) :
      W a b = 0 := sum_eq_zero fun i _ => zero a b i (h i)
  refine ⟨W,?_,?_,?_,?_,?_,off⟩
  · have e := sums r 0
    rw [(pin 0).1,(pin 0).2] at e
    rw [one r r r e,Fin.sum_univ_two]
    norm_num [atom,(pin 0).1,(pin 0).2,(pin 1).1,(pin 1).2]
  · intro a b
    by_cases hit : ∃ k : Fin (m+1), a.val + b.val = target k
    · obtain ⟨k,e⟩ := hit
      rw [one a b k e,Fin.sum_univ_two]
      unfold atom
      split_ifs <;> norm_num
    · exact .inl (off a b (not_exists.mp hit))
  · intro a
    unfold W
    rw [rotateSum (fun b i c => atom a b i c),← xs a]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun c _ => ?_))
    by_cases h : X i c = a <;> simp [atom,h]
  · intro b
    unfold W
    rw [rotateSum (fun a i c => atom a b i c),← ys b]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun c _ => ?_))
    by_cases h : Y i c = b <;> simp [atom,h]
  · intro k
    have p (a b : Fin (m+1)) : (if a.val+b.val = target k then W a b else 0) =
        ∑ c, atom a b k c := by
      split
      · exact one a b k ‹_›
      · exact (zero a b k ‹_›).symm
    simp_rw [p]
    rw [rotateSum (fun a b c => atom a b k c),rotateSum (fun b c a => atom a b k c)]
    have mass (c : Fin 2) : (∑ a, ∑ b, atom a b k c) = 1/2 := by
      simp only [atom,ite_and,sum_ite_irrel,sum_ite_eq,mem_univ,if_true,
        sum_const_zero]
    rw [Fin.sum_univ_two,mass,mass]
    norm_num

private lemma fractional {m : ℕ} (r : Fin (m+1)) (hl : 3 ≤ r.val) (hr : r.val+3 ≤ m) :
    ∃ W, Half r W := by
  let z := r.val-3
  have hz : z+6 ≤ m := by omega
  have eq : r.val = z+3 := by omega
  let X (i : Fin (m+1)) (c : Fin 2) : Fin (m+1) :=
    ⟨(slots z i c).1, Nat.lt_succ_of_le (slotVals hz i c).1⟩
  let Y (i : Fin (m+1)) (c : Fin 2) : Fin (m+1) :=
    ⟨(slots z i c).2, Nat.lt_succ_of_le (slotVals hz i c).2.1⟩
  refine halfOfSlots (by omega) r X Y (fun i c => (slotVals hz i c).2.2) ?_ ?_ ?_
  · intro c
    have pair : slots z r = ![(z+3,z+3),(z+3,z+3)] := by
      unfold slots; split_ifs <;> first | rfl | omega
    fin_cases c <;> constructor <;> apply Fin.ext <;> simp [X,Y,pair,eq]
  · intro a
    have e := slotsStock hz (fun x => if x = a.val then (1/2 : ℝ) else 0)
      Prod.fst (.inl rfl)
    change (∑ i, ∑ c, if (X i c).val = a.val then (1/2 : ℝ) else 0) =
      2 * (∑ i : Fin (m+1), if i.val = a.val then (1/2 : ℝ) else 0) at e
    norm_num [Fin.val_inj] at e
    simpa only [Fin.sum_univ_two] using e
  · intro b
    have e := slotsStock hz (fun x => if x = b.val then (1/2 : ℝ) else 0)
      Prod.snd (.inr rfl)
    change (∑ i, ∑ c, if (Y i c).val = b.val then (1/2 : ℝ) else 0) =
      2 * (∑ i : Fin (m+1), if i.val = b.val then (1/2 : ℝ) else 0) at e
    norm_num [Fin.val_inj] at e
    simpa only [Fin.sum_univ_two] using e

end RankPin

open RankPin

theorem rank_pair_pinned_cell_obstruction (m : ℕ) (r : Fin (m+1))
    (hl : 3 ≤ r.val) (hr : r.val+3 ≤ m) :
    StrictMono (target (m:=m)) ∧
    (∃ A B : Equiv.Perm (Fin (m+1)), ∀ i, (A i).val + (B i).val = target i) ∧
    (∃ W, Half r W) ∧
    ¬∃ A B : Equiv.Perm (Fin (m+1)), A r = r ∧ B r = r ∧
      ∀ i, (A i).val + (B i).val = target i := by
  exact ⟨RankPin.increasing m (by omega), RankPin.ordinary m (by omega),
    RankPin.fractional r hl hr, RankPin.obstruction r (by omega)⟩
