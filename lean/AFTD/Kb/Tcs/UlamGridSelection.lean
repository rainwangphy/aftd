import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRankGrid
import AFTD.Kb.Tcs.UlamMixingCoupling
import AFTD.Kb.Tcs.UlamMarkedCoupling
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_grid_selection

Topic: combinatorics   Node: 724b8d34aa74

Provenance: helper lemma. IN-3847, OP-4544. Rank grid variant of Sections 3–6 of state/campaigns/ulam_anticode_conjecture/coupling.md. Partial resolution of arXiv:2403.02276 Conjecture 1 in the direction of arXiv:2612.40620 Section 6 Problem 2.

With two colors per cell, thin overlap neighborhoods and the given marginal frequency bounds, select two strings avoiding common colors on W and using only D sums outside a set of size at most 2K. Here a linear bound in the color frequency and mixing coefficient suffices.
-/

set_option maxHeartbeats 1200000

namespace UPolyPick
open UPath UBound Finset
open scoped Classical

private lemma flag_incidence {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
    {P : α → ℝ} {m : ℕ} (pn : ∀ x, 0 ≤ P x) (pt : ∑ x, P x = 1)
    (C : α → Finset ι) (cap : ∀ x, (C x).card ≤ m) :
    (∑ i : ι, ∑ x with i ∈ C x, P x) ≤ (m : ℝ) := by
  calc
    _ = ∑ x, ∑ i : ι, if i ∈ C x then P x else 0 := by
      simp only [sum_filter]
      rw [sum_comm]
    _ ≤ ∑ x, (m : ℝ) * P x := by
      refine sum_le_sum fun x _ => ?_
      rw [Fintype.sum_ite_mem (C x) (fun _ => P x), sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap x) (pn x)
    _ = _ := by rw [← mul_sum, pt, mul_one]

private lemma flag_joint {α β ι : Type} [Fintype α] [Fintype β]
    [Fintype ι] [DecidableEq ι]
    {r p : ℝ} {m : ℕ} {P : α → ℝ} {Q : β → ℝ} {L : α → β → ℝ}
    (rn : 0 ≤ r) (pp : 0 < p) (small : 16*(m:ℝ)*(p+2*r) ≤ 1)
    (pn : ∀ x, 0 ≤ P x) (qn : ∀ y, 0 ≤ Q y) (ln : ∀ x y, 0 ≤ L x y)
    (pt : ∑ x, P x = 1) (qt : ∑ y, Q y = 1) (hc : UGrid.Mix P Q L r)
    (C : α → Finset ι) (D : β → Finset ι)
    (cap : ∀ x, (C x).card ≤ m) (dap : ∀ y, (D y).card ≤ m)
    (left : ∀ i : ι, (∑ x with i ∈ C x, P x) ≤ p)
    (right : ∀ i : ι, (∑ y with i ∈ D y, Q y) ≤ p)
    (E : Finset (α × β)) (bad : ∀ z ∈ E, ∃ i, i ∈ C z.1 ∧ i ∈ D z.2) :
    (∑ z ∈ E, L z.1 z.2) ≤ 1/16 := by
  by_cases ne : E.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ne, sum_empty]
    norm_num
  haveI : Nonempty ι := by
    obtain ⟨z,hz⟩ := ne
    obtain ⟨i,_⟩ := bad z hz
    exact ⟨i⟩
  let U (i : ι) := univ.filter fun x => i ∈ C x
  let V (i : ι) := univ.filter fun y => i ∈ D y
  let a (i : ι) := ∑ x ∈ U i, P x
  let b (i : ι) := ∑ y ∈ V i, Q y
  have totalA : (∑ i, a i) ≤ (m:ℝ) := flag_incidence pn pt C cap
  have totalB : (∑ i, b i) ≤ (m:ℝ) := flag_incidence qn qt D dap
  have point (i : ι) : (∑ x ∈ U i, ∑ y ∈ V i, L x y) ≤
      (a i + b i) * (p+2*r) / 2 := by
    have an : 0 ≤ a i := sum_nonneg fun x _ => pn x
    have bn : 0 ≤ b i := sum_nonneg fun y _ => qn y
    have e := hc (fun x => i ∈ C x) (fun y => i ∈ D y)
    have ea : UGrid.pr P (fun x => i ∈ C x) = a i := by
      unfold UGrid.pr a U
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : i ∈ C x <;> simp [h]
    have eb : UGrid.pr Q (fun y => i ∈ D y) = b i := by
      unfold UGrid.pr b V
      rw [sum_filter]
      refine sum_congr rfl fun y _ => ?_
      by_cases h : i ∈ D y <;> simp [h]
    rw [ea,eb] at e
    unfold UGrid.joint at e
    have bound : (∑ x ∈ U i, ∑ y ∈ V i, L x y) ≤ a i*b i + r*(a i+b i) := by
      refine le_trans (le_of_eq ?_) e
      unfold U V
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : i ∈ C x
      · rw [if_pos h,sum_filter]
        refine sum_congr rfl fun y _ => ?_
        by_cases d : i ∈ D y <;> simp [h,d]
      · simp [h]
    refine bound.trans ?_
    have al : a i ≤ p := left i
    have bl : b i ≤ p := right i
    linarith only [mul_le_mul_of_nonneg_left al bn, mul_le_mul_of_nonneg_left bl an]
  have pick (z : α × β) : ∃ i, z ∈ E → i ∈ C z.1 ∧ i ∈ D z.2 := by
    by_cases hz : z ∈ E
    · obtain ⟨i,h⟩ := bad z hz
      exact ⟨i,fun _ => h⟩
    exact ⟨Classical.arbitrary ι,fun e => (hz e).elim⟩
  choose tag good using pick
  have into (z) (_ : z ∈ E) : tag z ∈ (univ : Finset ι) := mem_univ _
  calc
    _ = ∑ i : ι, ∑ z ∈ E with tag z = i, L z.1 z.2 :=
      (sum_fiberwise_of_maps_to into (fun z => L z.1 z.2)).symm
    _ ≤ ∑ i, ∑ x ∈ U i, ∑ y ∈ V i, L x y := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_product']
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => ln z.1 z.2)
      intro z hz
      obtain ⟨ze,eq⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := good z ze
      rw [eq] at l r
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,l⟩,mem_filter.mpr ⟨mem_univ _,r⟩⟩
    _ ≤ ∑ i, (a i + b i) * (p+2*r) / 2 := sum_le_sum fun i _ => point i
    _ = ((∑ i, a i) + (∑ i, b i)) * (p+2*r) / 2 := by
      rw [← sum_div, ← sum_mul, sum_add_distrib]
    _ ≤ _ := by
      have pair := mul_le_mul_of_nonneg_right (add_le_add totalA totalB)
        (show 0 ≤ p+2*r by positivity)
      linarith only [pair,small]

variable {n N J K : ℕ} [NeZero N]

-- A row records its marked labels in A paired with either of their colors.
private noncomputable def keys (K : ℕ) (C : ZMod N → Finset (Fin N)) (A : Pool n)
    (S : Row n N → Pool n) (x : Row n N) : Finset (Fin n × Fin N) :=
  if (S x).card ≤ K then
    (S x ∩ A).biUnion fun i => (C (x i)).image fun c => (i,c)
  else ∅

private lemma keys_mem (K : ℕ) (C : ZMod N → Finset (Fin N)) (A : Pool n)
    (S : Row n N → Pool n) (x : Row n N) (i : Fin n) (c : Fin N) :
    (i,c) ∈ keys K C A S x ↔ (S x).card ≤ K ∧ i ∈ S x ∧ i ∈ A ∧ c ∈ C (x i) := by
  by_cases h : (S x).card ≤ K
  · rw [keys, if_pos h, mem_biUnion]
    constructor
    · rintro ⟨j,hj,e⟩
      obtain ⟨d,hd,t⟩ := mem_image.mp e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
      exact ⟨h,(mem_inter.mp hj).1,(mem_inter.mp hj).2,hd⟩
    rintro ⟨_,l,r,t⟩
    exact ⟨i,mem_inter.mpr ⟨l,r⟩,mem_image.mpr ⟨c,t,rfl⟩⟩
  simp [keys,h]

private lemma keys_card (K : ℕ) (C : ZMod N → Finset (Fin N)) (two : ∀ j, (C j).card ≤ 2)
    (A : Pool n) (S : Row n N → Pool n) (x : Row n N) :
    (keys K C A S x).card ≤ 2*K := by
  by_cases h : (S x).card ≤ K
  · rw [keys, if_pos h]
    calc
      _ ≤ ∑ i ∈ S x ∩ A, ((C (x i)).image fun c => (i,c)).card := card_biUnion_le
      _ ≤ ∑ _i ∈ S x ∩ A, 2 := sum_le_sum fun i _ => card_image_le.trans (two _)
      _ ≤ 2*K := by
        rw [sum_const,smul_eq_mul,mul_comm]
        exact Nat.mul_le_mul_left 2 ((card_le_card inter_subset_left).trans h)
  simp [keys,h]

private lemma key_prob {p : ℝ} (pp : 0 < p) (K : ℕ) (C : ZMod N → Finset (Fin N))
    (A : Pool n) (S : Row n N → Pool n) (X : Finset (Row n N)) (xn : X.Nonempty)
    (bound : ∀ i ∈ A, ∀ c : Fin N, ((X.filter fun x => c ∈ C (x i)).card:ℝ) ≤ p*X.card) :
    ∀ j : Fin n × Fin N, (∑ x with j ∈ keys K C A S x, uniformOn X x) ≤ p := by
  rintro ⟨i,c⟩
  by_cases hi : i ∈ A
  · calc
      _ ≤ ∑ x : Row n N with c ∈ C (x i), uniformOn X x := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => un X x)
        intro x hx
        have h := (keys_mem K C A S x i c).mp (mem_filter.mp hx).2
        exact mem_filter.mpr ⟨mem_univ _,h.2.2.2⟩
      _ ≤ p := by
        have xp : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr xn
        have eq := usum X (fun x => if c ∈ C (x i) then 1 else 0)
        simp only [mul_ite,mul_one,mul_zero,← sum_filter,sum_const,nsmul_eq_mul] at eq
        rw [eq,div_le_iff₀ xp]
        simpa using bound i hi c
  simp [keys_mem,hi,pp.le]

def Hit (C : ZMod N → Finset (Fin N)) (S T : Pool n) (x y : Row n N) : Prop :=
  ∃ i ∈ S, i ∉ T ∧ ¬Disjoint (C (x i)) (C (y i))

def Bad (K : ℕ) (C : ZMod N → Finset (Fin N)) (X E : Finset (Row n N))
    (S T : Row n N → Pool n) (x y : Row n N) : Prop :=
  x ∉ X ∨ x ∈ E ∨ K < (S x).card ∨ Hit C (S x) (T y) x y

def Double (K : ℕ) (C : ZMod N → Finset (Fin N)) (A : Pool n) (S T : Row n N → Pool n)
    (x y : Row n N) : Prop :=
  ∃ j, j ∈ keys K C A S x ∧ j ∈ keys K C A T y

-- Fixing one singly marked label and the opposite value costs at most 5/N
-- in conditional mass. Thinness bounds the number of values to be excluded.
private lemma hit_bound {b : ℝ} (bp : 0 < b) (cheap : 40*K*b ≤ 1)
    (C : ZMod N → Finset (Fin N))
    (thin : ∀ i, ((univ.filter fun j => ¬Disjoint (C i) (C j)).card:ℝ) ≤ N*b)
    (X : Finset (Row n N)) (S T : Row n N → Pool n) (W : Row n N → Row n N → ℝ)
    (wn : ∀ x y, 0 ≤ W x y) (cap : Cap S T W (uniformOn X))
    (x : Row n N) (sz : (S x).card ≤ K) (Y : Finset (Row n N))
    (bad : ∀ y ∈ Y, Hit C (S x) (T y) x y) :
    (∑ y ∈ Y, W x y) ≤ uniformOn X x / 8 := by
  have np : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have pn := un X x
  let Z (i : Fin n) := Y.filter fun y => i ∉ T y ∧ ¬Disjoint (C (x i)) (C (y i))
  have layer (i : Fin n) (hi : i ∈ S x) :
      (∑ y ∈ Z i, W x y) ≤ uniformOn X x * (5*b) := by
    let cells := univ.filter fun j => ¬Disjoint (C (x i)) (C j)
    have into (y : Row n N) (hy : y ∈ Z i) : y i ∈ cells :=
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.2⟩
    have piece (j) (_ : j ∈ cells) :
        (∑ y ∈ Z i with y i = j, W x y) ≤ uniformOn X x * (5/(N:ℝ)) := by
      have h := cap x {i} (singleton_subset_iff.mpr hi) ((Z i).filter fun y => y i = j)
      rw [card_singleton,pow_one] at h
      apply h
      · intro y hy k hk
        rw [mem_singleton.mp hk]
        exact (mem_filter.mp (mem_filter.mp hy).1).2.1
      intro y hy z hz k hk
      rw [mem_singleton.mp hk]
      exact (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
    calc
      _ = ∑ j ∈ cells, ∑ y ∈ Z i with y i = j, W x y :=
        (sum_fiberwise_of_maps_to (g := fun y : Row n N => y i) into (W x)).symm
      _ ≤ ∑ _j ∈ cells, uniformOn X x * (5/(N:ℝ)) := sum_le_sum piece
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have nonneg : 0 ≤ uniformOn X x * (5/(N:ℝ)) := by positivity
        refine (mul_le_mul_of_nonneg_right (thin (x i)) nonneg).trans_eq ?_
        field_simp <;> ring
  calc
    _ ≤ ∑ y ∈ Y, ∑ i ∈ S x, if i ∉ T y ∧ ¬Disjoint (C (x i)) (C (y i))
        then W x y else 0 := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨i,hi,good⟩ := bad y hy
      have h := single_le_sum (s := S x)
        (f := fun k => if k ∉ T y ∧ ¬Disjoint (C (x k)) (C (y k)) then W x y else 0)
        (fun k _ => by split <;> first | exact wn x y | exact le_rfl) hi
      rw [if_pos good] at h
      exact h
    _ = ∑ i ∈ S x, ∑ y ∈ Z i, W x y := by
      rw [sum_comm]
      simp only [Z,sum_filter]
    _ ≤ ∑ _i ∈ S x, uniformOn X x * (5*b) := sum_le_sum layer
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_left_comm]
      have lim : ((S x).card:ℝ) ≤ K := by exact_mod_cast sz
      have pay : 40*(K:ℝ)*b ≤ 1 := by simpa using cheap
      have cost : ((S x).card:ℝ) * (5*b) ≤ 1/8 := by
        linarith only [pay, mul_le_mul_of_nonneg_right lim bp.le]
      exact (mul_le_mul_of_nonneg_left cost pn).trans_eq (by ring)

lemma toll {b : ℝ} (bp : 0 < b) (cheap : 40*K*b ≤ 1) (kp : K=256*(J+1))
    (C : ZMod N → Finset (Fin N))
    (thin : ∀ i, ((univ.filter fun j => ¬Disjoint (C i) (C j)).card:ℝ) ≤ N*b)
    (X E : Finset (Row n N)) (xn : X.Nonempty) (ex : 8*E.card ≤ X.card)
    (S T : Row n N → Pool n)
    (W : Row n N → Row n N → ℝ)
    (sn : (∑ x, uniformOn X x * ((S x).card:ℝ)) ≤ 18*(J+1:ℝ))
    (wn : ∀ x y, 0 ≤ W x y) (row : ∀ x, ∑ y, W x y = uniformOn X x)
    (cap : Cap S T W (uniformOn X)) :
    (∑ x, ∑ y, if Bad K C X E S T x y then W x y else 0) ≤ 3/8 := by
  have kpos : (0:ℝ) < K := by rw [kp]; positivity
  have xp : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr xn
  let P := uniformOn X
  have e : (∑ x, if x ∈ E then P x else 0) ≤ 1/8 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    calc
      _ ≤ ∑ _x ∈ E, (1:ℝ) / X.card := by
        refine sum_le_sum fun x _ => ?_
        unfold P uniformOn
        split <;> first | exact le_rfl | positivity
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_div_iff₀ xp (by norm_num),one_mul,mul_comm]
        exact_mod_cast ex
  have m : (∑ x, P x * ((S x).card:ℝ)) / K ≤ 1/8 := by
    rw [div_le_div_iff₀ kpos (by norm_num), one_mul]
    have ek : (K : ℝ) = 256*(J+1 : ℝ) := by exact_mod_cast kp
    unfold P
    linarith only [sn,ek,Nat.cast_nonneg (α := ℝ) J]
  calc
    _ ≤ ∑ x, ((if x ∈ E then P x else 0) + P x * (S x).card / K + P x/8) := by
      refine sum_le_sum fun x _ => ?_
      have nn := un X x
      have all : (∑ y, if Bad K C X E S T x y then W x y else 0) ≤ P x := by
        refine le_trans ?_ (row x).le
        refine sum_le_sum fun y _ => ?_
        split
        · exact le_rfl
        exact wn _ _
      have pn : 0 ≤ P x := nn
      have t : 0 ≤ P x * (S x).card / K := by positivity
      by_cases hx : x ∈ X
      swap
      · simpa [P,uniformOn,hx] using all
      by_cases he : x ∈ E
      · rw [if_pos he]
        linarith only [all,t,pn]
      rw [if_neg he,zero_add]
      by_cases big : K < (S x).card
      · have le : P x ≤ P x * (S x).card / K := (le_div_iff₀ kpos).mpr
          (mul_le_mul_of_nonneg_left (by exact_mod_cast big.le) pn)
        linarith only [all,le,pn]
      rw [← sum_filter]
      refine le_trans ?_ (le_add_of_nonneg_left t)
      refine hit_bound bp cheap C thin X S T W wn cap x (le_of_not_gt big) _ ?_
      intro y hy
      have b := (mem_filter.mp hy).2
      exact ((b.resolve_left (not_not.mpr hx)).resolve_left he).resolve_left big
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← sum_div,← sum_div]
      have h : ∑ x, P x = 1 := unit X xn
      linarith only [e,m,h]

lemma select {r p : ℝ} (rn : 0 ≤ r) (pp : 0 < p)
    (small : 16*((2*K:ℕ):ℝ)*(p+2*r) ≤ 1)
    (X Y E F : Finset (Row n N)) (xn : X.Nonempty) (yn : Y.Nonempty)
    (C : ZMod N → Finset (Fin N)) (two : ∀ i, (C i).card ≤ 2) (A : Pool n)
    (S T : Row n N → Pool n)
    (W : Row n N → Row n N → ℝ)
    (wn : ∀ x y, 0 ≤ W x y) (row : ∀ x, ∑ y, W x y = uniformOn X x)
    (hc : UGrid.Mix (uniformOn X) (uniformOn Y) W r)
    (left : ∀ i ∈ A, ∀ c : Fin N, ((X.filter fun x => c ∈ C (x i)).card:ℝ) ≤ p*X.card)
    (right : ∀ i ∈ A, ∀ c : Fin N, ((Y.filter fun y => c ∈ C (y i)).card:ℝ) ≤ p*Y.card)
    (lr : (∑ x, ∑ y, if Bad K C X E S T x y then W x y else 0) ≤ 3/8)
    (rl : (∑ y, ∑ x, if Bad K C Y F T S y x then W x y else 0) ≤ 3/8) :
    ∃ x y, W x y ≠ 0 ∧ ¬Bad K C X E S T x y ∧ ¬Bad K C Y F T S y x ∧
      ¬Double K C A S T x y := by
  have db := flag_joint rn pp small (un X) (un Y) wn
    (unit X xn) (unit Y yn) hc (keys K C A S) (keys K C A T)
    (keys_card K C two A S) (keys_card K C two A T)
    (key_prob pp K C A S X xn left) (key_prob pp K C A T Y yn right)
    (univ.filter fun z => Double K C A S T z.1 z.2) (fun z hz => (mem_filter.mp hz).2)
  rw [sum_filter, Fintype.sum_prod_type] at db
  rw [sum_comm] at rl
  by_contra no
  have all : (∑ x, ∑ y, W x y) ≤ ∑ x, ∑ y,
        ((if Bad K C X E S T x y then W x y else 0) +
         (if Bad K C Y F T S y x then W x y else 0) +
         (if Double K C A S T x y then W x y else 0)) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases l : Bad K C X E S T x y
    · rw [if_pos l]
      split_ifs <;> linarith only [wn x y]
    by_cases r : Bad K C Y F T S y x
    · rw [if_pos r,if_neg l]
      split_ifs <;> linarith only [wn x y]
    by_cases d : Double K C A S T x y
    · rw [if_pos d,if_neg l,if_neg r]
      linarith only [wn x y]
    have z : W x y = 0 := by
      by_contra h
      exact no ⟨x,y,h,l,r,d⟩
    simp [z]
  simp only [row, unit X xn, sum_add_distrib] at all
  linarith only [all,lr,rl,db]
end UPolyPick

open Finset

theorem ulam_grid_selection {n N J D K : ℕ} [NeZero N] {b p : ℝ}
    (le : n ≤ N) (dp : 0 < D) (bp : 0 < b) (bs : b ≤ 1/20000)
    (cost : 96*(n:ℝ)*N < Real.exp ((D:ℝ)*b^2/1024))
    (kp : K=256*(J+1)) (pp : 0 < p) (small : 16*((2*K:ℕ):ℝ)*(p+2*(800*b)) ≤ 1)
    (cheap : 40*K*b ≤ 1) (C : ZMod N → Finset (Fin N)) (two : ∀ i, (C i).card ≤ 2)
    (thin : ∀ i, ((univ.filter fun j => ¬Disjoint (C i) (C j)).card:ℝ) ≤ N*b)
    (X Y : Finset (Fin n → ZMod N)) (xn : X.Nonempty) (yn : Y.Nonempty)
    (mass : Real.log ((N:ℝ)^n/X.card) ≤ J+1) (full : Real.log ((N:ℝ)^n/Y.card) ≤ J+1)
    (W : Finset (Fin n))
    (left : ∀ i ∈ W, ∀ c : Fin N, ((X.filter fun x => c ∈ C (x i)).card:ℝ) ≤ p*X.card)
    (right : ∀ i ∈ W, ∀ c : Fin N, ((Y.filter fun y => c ∈ C (y i)).card:ℝ) ≤ p*Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y, ∃ (r : Fin D → ZMod N) (S : Finset (Fin n)),
      S.card ≤ 2*K ∧ (∀ i ∉ S, ∃ h, r h = x i + y i) ∧
      ∀ i ∈ W, Disjoint (C (x i)) (C (y i)) := by
  classical
  let m (i j : ZMod N) : ℝ := if ¬Disjoint (C i) (C j) then 1 else 0
  have mb (i j) : 0 ≤ m i j ∧ m i j ≤ 1 := by
    unfold m
    split <;> norm_num
  have mr (i) : ∑ j, m i j ≤ N*b := by
    unfold m
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact thin i
  have mc (j) : ∑ i, m i j ≤ N*b := by
    refine le_trans (le_of_eq ?_) (mr j)
    refine sum_congr rfl fun i _ => ?_
    unfold m
    exact if_congr (not_congr disjoint_comm) rfl rfl
  obtain ⟨r,E,F,S,T,L,ex,fy,sx,ty,ln,row,col,hc,cap,revCap,good⟩ :=
    ulam_mixing_coupling le dp bp bs cost m mb mr mc X Y xn yn mass full
  have lr := UPolyPick.toll bp cheap kp C thin X E xn ex S T L sx ln row cap
  have rl := UPolyPick.toll bp cheap kp C thin Y F yn fy T S (fun y x => L x y) ty
    (fun y x => ln x y) col revCap
  obtain ⟨x,y,h,nl,nr,nd⟩ := UPolyPick.select (show 0 ≤ 800*b by positivity) pp small X Y E F xn yn C two W S T L
    ln row hc left right lr rl
  unfold UPolyPick.Bad at nl nr
  push Not at nl nr
  obtain ⟨hx,xe,ls,noL⟩ := nl
  obtain ⟨hy,yf,rt,noR⟩ := nr
  have outside := good x hx xe y hy yf h
  refine ⟨x,hx,y,hy,r,S x ∪ T y,(card_union_le _ _).trans (by omega),
    fun i hi => (outside i hi).2,?_⟩
  intro i iw
  by_contra clash
  by_cases l : i ∈ S x
  · by_cases t : i ∈ T y
    · obtain ⟨c,cl,cr⟩ := not_disjoint_iff.mp clash
      exact nd ⟨(i,c),(UPolyPick.keys_mem K C W S x i c).mpr ⟨ls,l,iw,cl⟩,
        (UPolyPick.keys_mem K C W T y i c).mpr ⟨rt,t,iw,cr⟩⟩
    exact noL ⟨i,l,t,clash⟩
  by_cases t : i ∈ T y
  · exact noR ⟨i,t,l,fun d => clash d.symm⟩
  have mm := (outside i (by simp [l,t])).1
  simp [m,clash] at mm
