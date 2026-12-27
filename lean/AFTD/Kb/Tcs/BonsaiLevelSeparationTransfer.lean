import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiFiniteSpineWeights
import AFTD.Kb.Tcs.BonsaiTerminalRankOneIdeals
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiLevelStopMatch
import AFTD.Kb.Tcs.BonsaiLevelCrossRead
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# bonsai_level_separation_transfer

Topic: combinatorics   Node: ed75ad7c1a63

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2536. Transfer separation to the unrestricted competitor.

With g≥4, assume the separated levels, matching leaf counts and level counts from depth g on of bonsai_level_stop_match. If for one i from 2 through g the counts of crossing ideals of size i+1 agree at all nonunary levels of A, then B satisfies the same separation condition as A.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiFar
open Finset Polynomial BonsaiCrown
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
variable {n d L g i k j a b r m : ℕ} {A B : Fin n → Fin n → Prop} {x y z : Fin n}
variable {p q u v : Polynomial ℤ} {S T : Finset (Fin n)}

def same (k : ℕ) (p q : Polynomial ℤ) := ∀ i ≤ k, p.coeff i = q.coeff i

lemma same.refl (k : ℕ) (p : Polynomial ℤ) : same k p p := fun _ _ => rfl
lemma same.symm (h : same k p q) : same k q p := fun i l => (h i l).symm
lemma same.trans (h : same k p q) (f : same k q v) : same k p v :=
  fun i l => (h i l).trans (f i l)
lemma same.add (h : same k p q) (f : same k u v) : same k (p+u) (q+v) := by
  intro i l
  rw [coeff_add,coeff_add,h i l,f i l]
lemma same.sub (h : same k p q) (f : same k u v) : same k (p-u) (q-v) := by
  intro i l
  rw [coeff_sub,coeff_sub,h i l,f i l]
lemma same.mul (h : same k p q) (f : same k u v) : same k (p*u) (q*v) := by
  intro i l
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun t e => ?_
  have a := mem_antidiagonal.mp e
  rw [h t.1 (by omega),f t.2 (by omega)]

lemma same.prod {p q : Fin n → Polynomial ℤ} (h : ∀ x ∈ S, same k (p x) (q x)) :
    same k (∏ x ∈ S, p x) (∏ x ∈ S, q x) := by
  induction S using Finset.induction_on with
  | empty => exact .refl _ _
  | @insert x s e ih =>
    rw [prod_insert e,prod_insert e]
    exact (h _ (mem_insert_self _ _)).mul (ih (fun a b => h _ (mem_insert_of_mem b)))

def geom (m : ℕ) : Polynomial ℤ := ∑ i ∈ range (m+1), X^i

lemma geom_c (h : i ≤ m) : (geom m).coeff i = 1 := by
  rw [geom,finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr (by omega)),coeff_X_pow_self]
  intro j _ ne
  rw [coeff_X_pow,if_neg (Ne.symm ne)]

def full (k : ℕ) (p : Polynomial ℤ) := ∀ i ≤ k, p.coeff i = 1

lemma full.same (h : full k p) : same k p (geom k) := fun i l =>
  (h i l).trans (geom_c l).symm

lemma full.prod {p : Fin n → Polynomial ℤ} (h : ∀ x ∈ S, full k (p x)) :
    BonsaiFar.same k (∏ x ∈ S, p x) (geom k ^ S.card) := by
  simpa only [prod_const] using BonsaiFar.same.prod (q:=fun _ => geom k)
    (fun x e => (h x e).same)


def nn (p : Polynomial ℤ) := ∀ i, 0 ≤ p.coeff i
lemma nn.mul (hp : nn p) (hq : nn q) : nn (p*q) := by
  intro i
  rw [coeff_mul]
  exact sum_nonneg (fun z _ => mul_nonneg (hp z.1) (hq z.2))
lemma nn.one : nn 1 := by intro i; rw [coeff_one]; split <;> norm_num
lemma nn.pow (h : nn p) (a : ℕ) : nn (p^a) := by
  induction a with
  | zero => rw [pow_zero]; exact nn.one
  | succ a ih => rw [pow_succ]; exact ih.mul h

lemma nn.rest (h : nn p) (z : p.coeff 0 = 1) : nn (p-1) := by
  intro i
  rw [coeff_sub,coeff_one]
  by_cases e : i=0
  · simp [e,z]
  rw [if_neg e,sub_zero]
  exact h i

lemma factor_le (hp : nn p) (hq : nn q) (a b : ℕ) :
    p.coeff a*q.coeff b ≤ (p*q).coeff (a+b) := by
  rw [coeff_mul]
  exact single_le_sum (f:=fun z : ℕ × ℕ => p.coeff z.1 * q.coeff z.2)
    (fun z _ => mul_nonneg (hp z.1) (hq z.2))
    (show (a,b) ∈ antidiagonal (a+b) from mem_antidiagonal.mpr rfl)

lemma geom_nn (g : ℕ) : nn (geom g) := by
  intro i
  rw [geom,finsetSum_coeff]
  refine sum_nonneg fun j _ => ?_
  rw [coeff_X_pow]
  split <;> norm_num

lemma geom_zero (g a : ℕ) : (geom g ^ a).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero,eval_pow,←coeff_zero_eq_eval_zero,geom_c (Nat.zero_le _),one_pow]

lemma geom_step (il : 1 ≤ i) (iu : i ≤ g) (k : ℕ) :
    (geom g ^ k).coeff i + 1 ≤ (geom g ^ (k+1)).coeff i := by
  have e := (geom_nn g).rest (geom_c (Nat.zero_le g))
  have s := factor_le ((geom_nn g).pow k) e 0 i
  rw [zero_add,geom_zero,coeff_sub,coeff_one,if_neg (by omega : i ≠ 0),
    geom_c iu,sub_zero,one_mul,mul_sub,mul_one,coeff_sub,←pow_succ] at s
  omega

lemma geom_many (il : 1 ≤ i) (iu : i ≤ g) (k : ℕ) : (k:ℤ) ≤ (geom g ^ k).coeff i := by
  induction k with
  | zero => simp [coeff_one,show i ≠ 0 by omega]
  | succ k ih => have := geom_step il iu k; omega

def F (g i k : ℕ) := (geom g ^ k).coeff i - (k:ℤ)

lemma F_one (h : i ≤ g) : F g i 1 = 0 := by simp [F,geom_c h]


lemma F_jump (hi : 2 ≤ i) (ig : i ≤ g) (a b : ℕ) :
    F g i (a+1) + F g i (b+1) ≤ F g i (a+b+1) ∧
    (0 < a → 0 < b → F g i (a+1) + F g i (b+1) < F g i (a+b+1)) := by
  let P := geom g
  have e : P * ((P^a-1)*(P^b-1)) =
      P^(a+b+1)-P^(a+1)-P^(b+1)+P := by
    simp only [pow_succ,pow_add]
    ring
  have q := ((geom_nn g).pow a).rest (geom_zero g a)
  have r := ((geom_nn g).pow b).rest (geom_zero g b)
  have h := factor_le q r 1 (i-1)
  rw [show 1+(i-1)=i by omega,coeff_sub,coeff_sub,coeff_one,if_neg (by decide : (1:ℕ) ≠ 0),
      coeff_one,if_neg (by omega : i-1 ≠ 0),sub_zero,sub_zero] at h
  have t := factor_le (geom_nn g) (q.mul r) 0 i
  unfold P at e
  rw [zero_add,geom_c (Nat.zero_le g),one_mul,e,coeff_add,coeff_sub,coeff_sub,geom_c ig] at t
  have z := (q.mul r) i
  unfold F
  constructor
  · omega
  intro pa pb
  have u := geom_many (by omega : 1 ≤ i-1) (by omega : i-1 ≤ g) b
  have w := geom_many (by omega : (1:ℕ) ≤ 1) (by omega : 1 ≤ g) a
  have bnd := mul_pos (show 0 < (geom g ^ a).coeff 1 by omega)
    (show 0 < (geom g ^ b).coeff (i-1) by omega)
  omega

lemma F_fold (hi : 2 ≤ i) (ig : i ≤ g) (w : Fin n → ℕ) (S : Finset (Fin n)) :
    (∑ x ∈ S, F g i (w x+1)) ≤ F g i ((∑ x ∈ S, w x)+1) ∧
    ((∑ x ∈ S, F g i (w x+1)) = F g i ((∑ x ∈ S, w x)+1) →
      ∀ x ∈ S, ∀ y ∈ S, 0 < w x → 0 < w y → x=y) := by
  induction S using Finset.induction_on with
  | empty => simp [F_one ig]
  | @insert x s e ih =>
    rw [sum_insert e,sum_insert e]
    have j := F_jump hi ig (w x) (∑ y ∈ s, w y)
    refine ⟨(add_le_add le_rfl ih.1).trans j.1,?_⟩
    intro eq
    have clash (y) (hy : y ∈ s) (p : 0 < w x) (q : 0 < w y) : False := by
      have m := j.2 p (lt_of_lt_of_le q (single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) hy))
      omega
    intro z hz y hy p q
    rcases mem_insert.mp hz with rfl|hzs <;> rcases mem_insert.mp hy with rfl|hys
    · rfl
    · exact (clash _ hys p q).elim
    · exact (clash _ hzs q p).elim
    · exact ih.2 (by omega) _ hzs _ hys p q

end
end BonsaiFar

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiFar
open Finset Polynomial BonsaiCrown
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {n d g i k m r : ℕ} {A B : Fin n → Fin n → Prop} {x y z : Fin n}

def head (ha : is_bonsai_ancestor_order A) (y : Fin n) := (first_stop ha y).choose
def ht (ha : is_bonsai_ancestor_order A) (y : Fin n) := dep A (head ha y)

lemma head_spec (ha : is_bonsai_ancestor_order A) (y : Fin n) :
    stop A (head ha y) ∧ A y (head ha y) ∧ ∀ z, stop A z → A y z → A (head ha y) z :=
  (first_stop ha y).choose_spec.1

private lemma stem_step (ha : is_bonsai_ancestor_order A) (h : dep A y < ht ha y) :
    ∃ z, dep A z = dep A y + 1 ∧ head ha z = head ha y ∧ I A y = 1 + X * I A z := by
  obtain ⟨sy,yp,below⟩ := head_spec ha y
  unfold ht at h
  have one : (kids A y).card = 1 := by
    by_contra ne
    exact h.not_ge (dep_mono ha (below y ne (ha.1 y)))
  obtain ⟨z,hz⟩ := card_eq_one.mp one
  obtain ⟨dz,yz⟩ := mem_kids.mp (show z ∈ kids A y by rw [hz,mem_singleton])
  have ne : head ha y ≠ y := by
    intro e
    rw [e] at h
    exact lt_irrefl _ h
  have u : head ha y ∈ (lower A y).erase y := mem_erase.mpr ⟨ne,lo.mpr yp⟩
  rw [lower_kids ha y,hz,singleton_biUnion] at u
  obtain ⟨sz,zq,under⟩ := head_spec ha z
  refine ⟨z,dz,ha.2.1 _ _ (under _ sy (lo.mp u)) (below _ sz (ha.2.2.1 _ _ _ yz zq)),?_⟩
  rw [I_eq ha y,hz,prod_singleton]

private lemma stem_geom_step (m : ℕ) : geom (m+1) = 1 + X * geom m := by
  unfold geom
  rw [sum_range_succ',pow_zero,add_comm,Finset.mul_sum]
  simp only [pow_succ']

private lemma stem_geom_off (h : m < k) : (geom m).coeff k = 0 := by
  rw [geom,finsetSum_coeff]
  apply sum_eq_zero
  intro i hi
  have l := mem_range.mp hi
  rw [coeff_X_pow,if_neg (show k ≠ i by omega)]

/-- Lift the polynomial at a stop through the unary vertices above it. -/
private lemma stem_formula (ha : is_bonsai_ancestor_order A) (m : ℕ)
    (h : ht ha y = dep A y + m) :
    I A y = geom m + X^m * (I A (head ha y) - 1) := by
  induction m generalizing y with
  | zero =>
    have e : head ha y = y :=
      ancestor_eq ha (ha.1 _) (head_spec ha y).2.1 (by simpa [ht] using h)
    have z : geom 0 = 1 := by simp [geom]
    rw [e,z,pow_zero,one_mul]
    ring
  | succ m ih =>
    obtain ⟨z,dz,ez,step⟩ := stem_step ha (y:=y) (by omega)
    have hz : ht ha z = dep A z + m := by
      unfold ht at h ⊢
      rw [ez]
      omega
    rw [step,ih (y:=z) hz,ez,stem_geom_step,pow_succ]
    ring

private lemma stem_product (ha : is_bonsai_ancestor_order A) (m : ℕ)
    (h : ht ha y = dep A y + m) :
    I A y = geom m + X^(m+1) * ∏ z ∈ kids A (head ha y), I A z := by
  rw [stem_formula ha m h,I_eq ha (head ha y),add_sub_cancel_left,pow_succ,mul_assoc]

private lemma stem_tail (ha : is_bonsai_ancestor_order A) (hy : dep A y = d+1)
    (h : ht ha y = d+r) (k : ℕ) (l : r ≤ k) :
    (I A y).coeff k = (∏ z ∈ kids A (head ha y), I A z).coeff (k-r) := by
  have a : dep A y ≤ ht ha y := dep_mono ha (head_spec ha y).2.1
  have e : ht ha y = dep A y + (r-1) := by omega
  rw [stem_product ha (r-1) e,show r-1+1 = r by omega,coeff_add,
    stem_geom_off (show r-1 < k by omega),zero_add,coeff_X_pow_mul',if_pos l]

lemma stem_full (ha : is_bonsai_ancestor_order A) (hy : dep A y = d+1)
    (h : d+k ≤ ht ha y) : full k (I A y) := by
  let r := ht ha y - d
  have a : dep A y ≤ ht ha y := dep_mono ha (head_spec ha y).2.1
  have hr : ht ha y = d+r := by omega
  intro i hi
  by_cases l : i < r
  · have e : ht ha y = dep A y + (r-1) := by omega
    rw [stem_product ha (r-1) e,coeff_add,geom_c (show i ≤ r-1 by omega),
      coeff_X_pow_mul',if_neg (show ¬r-1+1 ≤ i by omega),add_zero]
  have e : i = r := by omega
  rw [e,stem_tail ha hy hr r le_rfl,Nat.sub_self,coeff_zero_prod]
  apply prod_eq_one
  intro z _
  rw [I_eq ha z]
  simp

lemma stem_equal (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (hy : dep A y = dep B z) (h : ht ha y = ht hb z)
    (e : I A (head ha y) = I B (head hb z)) : I A y = I B z := by
  let m := ht ha y - dep A y
  have a : dep A y ≤ ht ha y := dep_mono ha (head_spec ha y).2.1
  have p : ht ha y = dep A y + m := by omega
  have q : ht hb z = dep B z + m := by omega
  rw [stem_formula ha m p,stem_formula hb m q,e]

private lemma stem_kids (ha : is_bonsai_ancestor_order A)
    (h : ∀ z, dep A x < dep A z → dep A z ≤ dep A x+g → ¬stop A z) :
    ∀ y ∈ kids A x, full g (I A y) := by
  intro y hy
  have dy := (mem_kids.mp hy).1
  apply stem_full ha dy
  by_contra bad
  unfold ht at bad
  have e := dep_mono ha (head_spec ha y).2.1
  exact h (head ha y) (by omega) (by omega) (head_spec ha y).1

lemma clean_R (ha : is_bonsai_ancestor_order A) (hi : 2 ≤ i) (ig : i ≤ g)
    (h : ∀ z, dep A x < dep A z → dep A z ≤ dep A x+g → ¬stop A z) :
    (R A x).coeff (i+1) = F g i (degree A x) := by
  have t := stem_kids ha h
  have b : same g (∏ y ∈ kids A x, I A y) (geom g ^ degree A x) := full.prod t
  have c : (∑ y ∈ kids A x, (I A y).coeff i) = (degree A x : ℤ) := by
    calc
      _ = ∑ _y ∈ kids A x, (1:ℤ) := sum_congr rfl (fun y hy => t y hy i ig)
      _ = _ := by simp [degree]
  rw [cross_R A x (show 0 < i by omega),c,I_eq ha x,coeff_add,coeff_X_mul,
    coeff_one,if_neg (show i+1 ≠ 0 by omega),zero_add,b i ig,F]

/-- After the first stop, a leaf has no further ideals. A branch gives at
least two choices at each of the next g sizes. -/
lemma stem_sign (ha : is_bonsai_ancestor_order A) (fa : far A g)
    (hy : dep A y = d+1) (h : ht ha y = d+r) :
    (∀ k, r < k → k ≤ r+g → (I A y).coeff k = 0) ∨
    (∀ k, r < k → k ≤ r+g → 1 < (I A y).coeff k) := by
  have s := (head_spec ha y).1
  have clean : ∀ z, dep A (head ha y) < dep A z →
      dep A z ≤ dep A (head ha y)+g → ¬stop A z := by
    intro z l u sz
    have ne : head ha y ≠ z := fun e => l.ne (congrArg (dep A) e)
    have sep := fa.2 _ _ s sz ne
    omega
  have b : same g (∏ z ∈ kids A (head ha y), I A z)
      (geom g ^ degree A (head ha y)) := full.prod (stem_kids ha clean)
  have read (k : ℕ) (l : r < k) (u : k ≤ r+g) :
      (I A y).coeff k = (geom g ^ degree A (head ha y)).coeff (k-r) := by
    rw [stem_tail ha hy h k l.le]
    exact b _ (by omega)
  by_cases e : degree A (head ha y) = 0
  · left
    intro k l u
    rw [read k l u,e,pow_zero,coeff_one,if_neg (show k-r ≠ 0 by omega)]
  right
  intro k l u
  rw [read k l u]
  have t := geom_many (show 1 ≤ k-r by omega) (show k-r ≤ g by omega) (degree A (head ha y))
  unfold stop at s
  omega

end
end BonsaiFar

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiFar
open Finset Polynomial BonsaiCrown
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {n d g i : ℕ} {A B : Fin n → Fin n → Prop} {x y z : Fin n}

lemma degree_eq (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (fa : far A g) (fb : far B g) (levels : ∀ d, (level A d).card = (level B d).card)
    (xst : stop A x) (yst : stop B y) (e : dep A x = dep B y) :
    degree A x = degree B y := by
  have a := stop_step ha fa xst
  have b := stop_step hb fb yst
  rw [levels _,levels _,e] at a
  omega

lemma tip_injective (ha : is_bonsai_ancestor_order A) (fa : far A g)
    (leaf : (BonsaiLeaf.tips A univ).card = (BonsaiLeaf.tips B univ).card)
    (t : tipDepths A = tipDepths B) :
    Set.InjOn (dep B) (↑(BonsaiLeaf.tips B univ) : Set (Fin n)) := by
  have inj : Set.InjOn (dep A) (↑(BonsaiLeaf.tips A univ) : Set (Fin n)) := by
    intro x hx y hy e
    exact stop_eq fa (tip_stop ha hx) (tip_stop ha hy) e
  apply card_image_iff.mp
  change (tipDepths B).card = _
  rw [← t,tipDepths,card_image_of_injOn inj,leaf]

/-- When a level loses one vertex and has just one leaf, all its other
vertices have degree one. -/
lemma drop_unique (hb : is_bonsai_ancestor_order B)
    (inj : Set.InjOn (dep B) (↑(BonsaiLeaf.tips B univ) : Set (Fin n)))
    (leaf : d ∈ tipDepths B)
    (drop : (∑ u ∈ level B d, degree B u) + 1 = (level B d).card) :
    ∀ y ∈ level B d, stop B y → ∀ z ∈ level B d, stop B z → y=z := by
  obtain ⟨x,hx,e⟩ := mem_image.mp leaf
  have mx : x ∈ level B d := mem_level.mpr e
  have zero := (tip_zero hb).mp hx
  let S := (level B d).erase x
  have pos (u : Fin n) (hu : u ∈ S) : 1 ≤ degree B u := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hu
    by_contra! bad
    exact ne (inj ((tip_zero hb).mpr (by omega)) hx ((mem_level.mp mem).trans e.symm))
  have s : (∑ u ∈ S, degree B u) = S.card := by
    rw [← add_sum_erase _ _ mx,zero,zero_add] at drop
    exact Nat.add_right_cancel (drop.trans (card_erase_add_one mx).symm)
  have only (u : Fin n) (hu : u ∈ level B d) (st : stop B u) : u = x := by
    by_contra ne
    have m : u ∈ S := mem_erase.mpr ⟨ne,hu⟩
    have lt : S.card < ∑ z ∈ S, degree B z := by
      rw [card_eq_sum_ones]
      exact sum_lt_sum pos ⟨u,m,lt_of_le_of_ne (pos u m) (Ne.symm st)⟩
    exact lt.ne s.symm
  intro y hy sy z hz sz
  exact (only y hy sy).trans (only z hz sz).symm

/-- An equality in the folded coefficient forces all positive degree excess
to occur at one vertex. -/
lemma growth_unique (hi : 2 ≤ i) (ig : i ≤ g) (S : Finset (Fin n))
    (f : Fin n → ℕ) (pos : ∀ u ∈ S, 1 ≤ f u) (c : ℕ)
    (count : (∑ u ∈ S, f u) + 1 = S.card + c)
    (coeff : (∑ u ∈ S, F g i (f u)) = F g i c) :
    ∀ y ∈ S, f y ≠ 1 → ∀ z ∈ S, f z ≠ 1 → y=z := by
  let w := fun u => f u - 1
  have val (u : Fin n) (hu : u ∈ S) : w u + 1 = f u := Nat.sub_add_cancel (pos u hu)
  have size : (∑ u ∈ S, w u) + S.card = ∑ u ∈ S, f u := by
    rw [card_eq_sum_ones,← sum_add_distrib]
    exact sum_congr rfl val
  have total : (∑ u ∈ S, w u)+1 = c := by omega
  have e : (∑ u ∈ S, F g i (w u+1)) = F g i ((∑ u ∈ S, w u)+1) := by
    rw [total,← coeff]
    exact sum_congr rfl (fun u hu => congrArg (F g i) (val u hu))
  intro y hy sy z hz sz
  apply (F_fold hi ig w S).2 e y hy z hz
  · have := val y hy
    omega
  · have := val z hz
    omega

lemma clear_after (fa : far A g) (st : stop A x)
    (back : ∀ y, stop B y → ∃ u, dep A u = dep B y ∧ stop A u) :
    ∀ y, dep A x < dep B y → dep B y ≤ dep A x+g → ¬stop B y := by
  intro y ly uy sy
  obtain ⟨u,e,su⟩ := back y sy
  have ne : x ≠ u := by
    intro h
    rw [h] at ly
    omega
  have := fa.2 x u st su ne
  omega

lemma level_coefficient (hb : is_bonsai_ancestor_order B) (hi : 2 ≤ i) (ig : i ≤ g)
    (h : ∀ y, d < dep B y → dep B y ≤ d+g → ¬stop B y) :
    (total B d).coeff (i+1) = ∑ u ∈ level B d, F g i (degree B u) := by
  rw [total,finsetSum_coeff]
  refine sum_congr rfl ?_
  intro u hu
  apply clean_R hb hi ig
  rw [mem_level.mp hu]
  exact h

lemma single_coefficient (ha : is_bonsai_ancestor_order A) (fa : far A g)
    (st : stop A x) (hi : 2 ≤ i) (ig : i ≤ g) :
    (total A (dep A x)).coeff (i+1) = F g i (degree A x) := by
  have h := clear_after (B:=A) fa st (fun y hy => ⟨y,rfl,hy⟩)
  rw [level_coefficient ha hi ig h, sum_eq_single_of_mem x (mem_level.mpr rfl)]
  intro y hy ne
  have u : degree A y = 1 := by
    by_contra bad
    exact ne (stop_eq fa bad st (mem_level.mp hy))
  rw [u,F_one ig]

lemma other_far (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (fa : far A g)
    (leaf : (BonsaiLeaf.tips A univ).card = (BonsaiLeaf.tips B univ).card)
    (eq : ∀ d, g ≤ d → (level A d).card = (level B d).card)
    (hg : 4 ≤ g)
    (sameR : ∃ i, 2 ≤ i ∧ i ≤ g ∧ ∀ x, stop A x →
      (total A (dep A x)).coeff (i+1) = (total B (dep A x)).coeff (i+1)) :
    far B g := by
  clear hg
  obtain ⟨levels,_,back⟩ := level_match ha hb fa leaf eq
  obtain ⟨i,hi,ig,test⟩ := sameR
  have t := tipDepths_eq ha hb fa leaf eq
  have inj := tip_injective ha fa leaf t
  have unique (x : Fin n) (st : stop A x) :
      ∀ y ∈ level B (dep A x), stop B y →
      ∀ z ∈ level B (dep A x), stop B z → y=z := by
    have count := stop_step ha fa st
    rw [levels _,levels _,level_step hb (dep_pos ha x)] at count
    by_cases h : degree A x = 0
    · have tip : dep A x ∈ tipDepths B := by
        rw [← t]
        exact mem_image.mpr ⟨x,(tip_zero ha).mpr h,rfl⟩
      rw [h,add_zero] at count
      exact drop_unique hb inj tip count
    have no : dep A x ∉ tipDepths B := by
      rw [← t]
      intro bad
      obtain ⟨u,m,e⟩ := mem_image.mp bad
      have a := stop_eq fa (tip_stop ha m) st e
      subst u
      exact h ((tip_zero ha).mp m)
    have c := test x st
    rw [single_coefficient ha fa st hi ig,
      level_coefficient hb hi ig (clear_after fa st back)] at c
    exact growth_unique hi ig _ (degree B) (off_tips hb no) _ count c.symm
  constructor
  · intro y sy
    obtain ⟨x,e,hx⟩ := back y sy
    rw [← e]
    exact fa.1 x hx
  intro y z sy sz ne
  obtain ⟨x,e,hx⟩ := back y sy
  obtain ⟨u,f,hu⟩ := back z sz
  have diff : x ≠ u := by
    intro b
    subst u
    exact ne (unique x hx y (mem_level.mpr e.symm) sy z (mem_level.mpr f.symm) sz)
  rw [← e,← f]
  exact fa.2 x u hx hu diff

end
end BonsaiFar

open Finset BonsaiFar in
theorem bonsai_level_separation_transfer {n g : ℕ} {A B : Fin n → Fin n → Prop}
    (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (fa : far A g)
    (leaf : (BonsaiLeaf.tips A univ).card = (BonsaiLeaf.tips B univ).card)
    (eq : ∀ d, g ≤ d → (level A d).card = (level B d).card)
    (hg : 4 ≤ g)
    (sameR : ∃ i, 2 ≤ i ∧ i ≤ g ∧ ∀ x, stop A x →
      (total A (dep A x)).coeff (i+1) = (total B (dep A x)).coeff (i+1)) :
    far B g := by
  exact BonsaiFar.other_far ha hb fa leaf eq hg sameR
