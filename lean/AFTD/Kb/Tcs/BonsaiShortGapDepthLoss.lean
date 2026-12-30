import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiSixLeafPellLoss
import AFTD.Kb.Tcs.BonsaiLeafDepthWindow
import AFTD.Kb.Tcs.BonsaiLeafChainWindow
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.BonsaiHookQuietIntervals
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiSparseHookDifference
import AFTD.Kb.Tcs.BonsaiForestRow

/-!
# bonsai_short_gap_depth_loss

Topic: combinatorics   Node: b94e7f11f5bc

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-3436 harvest of IN-2536, experiments 81178 and 81181, DepthTest.md. Uses the forest constructions of bonsai_six_leaf_pell_loss and the bivariate polynomials and centered sum of bonsai_leaf_depth_window. The obstruction concerns blank rows alone. It assumes no equality of scalar hook moments.

For every natural k there are two rooted trees of order 14+k, with four and three leaves respectively, whose numbers of vertices at inclusive depth 7+k agree. In the polynomial (Y−1)(H_A−H_B) both rows of Y-degrees two and three vanish identically. Yet the centered sum in column seven over rows four through 15+k, with each coefficient multiplied by its row index minus 7+k, is −6−k. Thus a two-row blank interval can give an arbitrarily large error even when the retained rows contain the entire depth window and the larger leaf count is four.
-/

namespace BonsaiShortGap
open Finset Polynomial BonsaiPell
open BonsaiLeaf (Base Plane form H)
open BonsaiWindow (formDiff)
open scoped Classical
noncomputable section
attribute [local instance] Forest.ft
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600

/- Track both polynomials on induced copies of a forest. The constant term
of the weighted form also records the derivative of the unweighted form. -/
private structure Data where
  n : ℕ
  l : ℕ
  f : Plane
  h : Plane

private def seed : Data :=
  ⟨1, 1, X + C (X-1), X-1⟩

private def joinD (s t : Data) : Data :=
  ⟨s.n+t.n, s.l+t.l, s.f*t.f, C (X^t.n)*s.h + C (X^s.n)*t.h⟩

private def grow (s : Data) : Data :=
  ⟨s.n+1, s.l, X*s.f + C ((X-1)*X^s.n), X*s.f - C (X^s.n) + s.h⟩

private structure Model (s : Data) where
  a : Forest
  size : sz a = s.n
  pos : 0 < s.n
  tipsEq : tips a = s.l
  value : s.f.eval 1 = X^s.n
  slope : (derivative s.f).eval 1 = -s.h.coeff 0
  maps : ∀ {n : ℕ} {A : Fin n → Fin n → Prop}, is_bonsai_ancestor_order A →
    ∀ g : a.V → Fin n, Function.Injective g → (∀ u v, A (g u) (g v) ↔ a.A u v) →
    form A (univ.image g) = s.f ∧ H A (univ.image g) = s.h

private def Good (s : Data) := Nonempty (Model s)

private lemma seedGood : Good seed := by
  refine ⟨⟨one, ?_, by decide, tipOne, ?_, ?_, ?_⟩⟩
  · rw [one,sz_cap,sz_nil] <;> rfl
  · simp [seed] <;> ring
  · simp [seed,derivative_sub] <;> ring
  intro n A ha g _ _
  let r := g (.inl ())
  have e : univ.image g = {r} := by
    ext z
    constructor
    · rintro hz
      obtain ⟨u,_,rfl⟩ := mem_image.mp hz
      change Unit ⊕ Empty at u
      rcases u with (u|u)
      · cases u; exact mem_singleton.mpr rfl
      · exact nomatch u
    · intro hz
      rw [mem_singleton.mp hz]
      exact mem_image_of_mem g (mem_univ _)
  have hr : r ∈ ({r} : Finset (Fin n)) := mem_singleton_self _
  have ht : ∀ x ∈ ({r} : Finset (Fin n)), A r x :=
    fun x hx => by rw [mem_singleton.mp hx]; exact ha.1 r
  rw [e,BonsaiLeaf.Hroot ha hr ht,BonsaiLeaf.tree_form ha hr ht]
  simp [seed,BonsaiLeaf.empty,H,BonsaiLeaf.blank,map_sub]
  <;> ring

private lemma joinGood {s t : Data} (hs : Good s) (ht : Good t) : Good (joinD s t) := by
  obtain ⟨p⟩ := hs
  obtain ⟨q⟩ := ht
  refine ⟨⟨plus p.a q.a, ?_, Nat.add_pos_left p.pos _, ?_, ?_, ?_, ?_⟩⟩
  · rw [sz_plus,p.size,q.size] <;> rfl
  · rw [tipPlus,p.tipsEq,q.tipsEq] <;> rfl
  · simp only [joinD,eval_mul,p.value,q.value,pow_add]
  · simp only [joinD,derivative_mul,eval_add,eval_mul,p.slope,q.slope,p.value,q.value,
      coeff_add,coeff_C_mul]
    ring
  intro n A ha g inj rel
  let u := fun x : p.a.V => g (.inl x)
  let v := fun y : q.a.V => g (.inr y)
  have iu : Function.Injective u := fun _ _ e => Sum.inl.inj (inj e)
  have iv : Function.Injective v := fun _ _ e => Sum.inr.inj (inj e)
  obtain ⟨fu,hu⟩ := p.maps ha u iu (fun x y => rel (.inl x) (.inl y))
  obtain ⟨fv,hv⟩ := q.maps ha v iv (fun x y => rel (.inr x) (.inr y))
  have dis : Disjoint (univ.image u) (univ.image v) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    obtain ⟨y,_,e⟩ := mem_image.mp hz'
    have h : (Sum.inr y : p.a.V ⊕ q.a.V) = .inl x := inj e
    cases h
  have apart : BonsaiLeaf.apart A (univ.image u) (univ.image v) := by
    intro x hx y hy
    obtain ⟨x',_,rfl⟩ := mem_image.mp hx
    obtain ⟨y',_,rfl⟩ := mem_image.mp hy
    exact ⟨fun e => (rel (.inl x') (.inr y')).mp e,fun e => (rel (.inr y') (.inl x')).mp e⟩
  have e : univ.image g = univ.image u ∪ univ.image v := by
    ext z
    simp only [mem_image,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨x,rfl⟩
      rcases x with (x|x)
      · exact .inl ⟨x,rfl⟩
      · exact .inr ⟨x,rfl⟩
    · rintro (⟨x,h⟩|⟨x,h⟩)
      · exact ⟨.inl x,h⟩
      · exact ⟨.inr x,h⟩
  have cu : (univ.image u).card = s.n := by rw [card_image_of_injective _ iu,card_univ]; exact p.size
  have cv : (univ.image v).card = t.n := by rw [card_image_of_injective _ iv,card_univ]; exact q.size
  rw [e,BonsaiLeaf.Hsum apart dis,BonsaiLeaf.mul_form apart dis,cu,cv,hu,hv,fu,fv]
  exact ⟨rfl,rfl⟩

private abbrev growModel {s : Data} (p : Model s) : Model (grow s) := by
  refine ⟨cap p.a, ?_, Nat.succ_pos _, ?_, ?_, ?_, ?_⟩
  · rw [sz_cap,p.size] <;> rfl
  · rw [tipCap _ (show 0 < sz p.a by rw [p.size]; exact p.pos),p.tipsEq] <;> rfl
  · simp only [grow,eval_add,eval_mul,eval_X,p.value,eval_C,pow_succ]
    ring
  · simp only [grow,derivative_add,derivative_mul,derivative_X,derivative_C,
      eval_add,eval_mul,eval_X,eval_one,eval_zero,p.value,p.slope,
      coeff_add,coeff_sub,coeff_X_mul_zero,coeff_C_zero]
    ring
  intro n A ha g inj rel
  let r := g (.inl ())
  let u := fun x : p.a.V => g (.inr x)
  have iu : Function.Injective u := fun _ _ e => Sum.inr.inj (inj e)
  obtain ⟨fu,hu⟩ := p.maps ha u iu (fun x y => rel (.inr x) (.inr y))
  have hr : r ∈ univ.image g := mem_image_of_mem g (mem_univ _)
  have top : ∀ x ∈ univ.image g, A r x := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact (rel (.inl ()) y).mpr True.intro
  have e : (univ.image g).erase r = univ.image u := by
    ext x
    simp only [mem_erase,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨ne,y,rfl⟩
      rcases y with (y|y)
      · cases y; exact (ne rfl).elim
      · exact ⟨y,rfl⟩
    · rintro ⟨y,rfl⟩
      refine ⟨?_,.inr y,rfl⟩
      intro bad
      have ee : (Sum.inr y : Unit ⊕ p.a.V) = .inl () := inj bad
      cases ee
  have cu : (univ.image u).card = s.n := by rw [card_image_of_injective _ iu,card_univ]; exact p.size
  have cg : (univ.image g).card = s.n+1 := by rw [← card_erase_add_one hr,e,cu]
  rw [BonsaiLeaf.Hroot ha hr top,BonsaiLeaf.tree_form ha hr top,e,cu,cg,hu,fu]
  refine ⟨rfl,?_⟩
  simp only [grow,BonsaiLeaf.blank,pow_succ,map_mul,map_sub,map_one]
  ring

private lemma growGood {s : Data} (h : Good s) : Good (grow s) := by
  obtain ⟨p⟩ := h
  exact ⟨growModel p⟩

private lemma realize {s : Data} (h : Good s) {n : ℕ} (en : s.n+1 = n) :
    ∃ A : Fin n → Fin n → Prop, is_bonsai_ancestor_order A ∧
      {x | ∀ y, A x y → x=y}.ncard = s.l ∧ H A univ = (grow s).h ∧
      (derivative (form A univ)).eval 1 = -(grow s).h.coeff 0 := by
  obtain ⟨p⟩ := h
  let e : Fin n ≃ (growModel p).a.V := (Fintype.equivFinOfCardEq ((growModel p).size.trans en)).symm
  have ha : is_bonsai_ancestor_order (liftA (growModel p).a e) := lift_order p.a e
  obtain ⟨hf,hh⟩ := (growModel p).maps ha e.symm e.symm.injective (by
    intro x y
    change (growModel p).a.A (e (e.symm x)) (e (e.symm y)) ↔ (growModel p).a.A x y
    rw [e.apply_symm_apply,e.apply_symm_apply])
  have ee : univ.image e.symm = univ := by
    ext x
    simp only [mem_image,mem_univ,true_and,iff_true]
    exact e.symm.surjective x
  rw [ee] at hf hh
  exact ⟨_,ha,(tipLift _ e).trans (growModel p).tipsEq,hh,by rw [hf]; exact (growModel p).slope⟩

/- A path indexed by its number of edges. Each displayed forest has
thirteen vertices before the final common root is attached. -/
private def line : ℕ → Data
  | 0 => seed
  | k+1 => grow (line k)

private def a13 :=
  grow (grow (joinD (line 2) (grow (joinD (line 1) (grow (joinD seed (line 2)))))))
private def b13 :=
  grow (grow (joinD (line 1) (grow (joinD seed (line 6)))))

private def extend (s : Data) : ℕ → Data
  | 0 => s
  | k+1 => grow (extend s k)

private lemma lineGood (k : ℕ) : Good (line k) := by
  induction k with
  | zero => exact seedGood
  | succ k ih => exact growGood ih

private lemma aGood : Good a13 :=
  growGood (growGood (joinGood (lineGood 2)
    (growGood (joinGood (lineGood 1) (growGood (joinGood seedGood (lineGood 2)))))))

private lemma bGood : Good b13 :=
  growGood (growGood (joinGood (lineGood 1) (growGood (joinGood seedGood (lineGood 6)))))

private lemma extGood {s : Data} (h : Good s) (k : ℕ) :
    Good (extend s k) ∧ (extend s k).n = s.n+k ∧ (extend s k).l = s.l := by
  induction k with
  | zero => exact ⟨h,rfl,rfl⟩
  | succ k ih =>
    refine ⟨growGood ih.1,?_,ih.2.2⟩
    change (extend s k).n+1 = s.n+(k+1)
    rw [ih.2.1,Nat.add_assoc]

private lemma c2 (p q : Plane) : (p*q).coeff 2 =
    p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [sum_range_succ]

private lemma c3 (p q : Plane) : (p*q).coeff 3 =
    p.coeff 0 * q.coeff 3 + p.coeff 1 * q.coeff 2 +
    p.coeff 2 * q.coeff 1 + p.coeff 3 * q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [sum_range_succ]

private lemma y1 (p : Plane) : (X*p).coeff 1 = p.coeff 0 := coeff_X_mul p 0
private lemma y2 (p : Plane) : (X*p).coeff 2 = p.coeff 1 := coeff_X_mul p 1
private lemma y3 (p : Plane) : (X*p).coeff 3 = p.coeff 2 := coeff_X_mul p 2

private def offset : Base := X^3+X^4+X^5-(X^8+X^8+X^8)

private def Low (s t : Data) : Prop :=
  s.n = t.n ∧
  (s.f-t.f).coeff 0 = 0 ∧ (s.f-t.f).coeff 1 = 0 ∧ (s.f-t.f).coeff 2 = 0 ∧
  (s.h-t.h).coeff 0 = offset ∧ (s.h-t.h).coeff 1 = X^7 ∧
  (s.h-t.h).coeff 2 = X^7 ∧ (s.h-t.h).coeff 3 = X^7

private lemma initial : Low (grow a13) (grow b13) := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [a13,b13,line,grow,joinD,seed,offset,coeff_sub,coeff_add,coeff_C_mul,
      coeff_X_mul_zero,y1,y2,y3,mul_coeff_zero,mul_coeff_one,c2,c3,coeff_C,coeff_X,
      coeff_one,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one]
    <;> norm_num <;> ring

private lemma lowStep {s t : Data} (h : Low s t) : Low (grow s) (grow t) := by
  obtain ⟨en,f0,f1,f2,h0,h1,h2,h3⟩ := h
  have ef : (grow s).f-(grow t).f = X*(s.f-t.f) := by
    simp only [grow,en]; ring
  have eh : (grow s).h-(grow t).h = X*(s.f-t.f)+(s.h-t.h) := by
    simp only [grow,en]; ring
  refine ⟨congrArg Nat.succ en,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [ef,eh,coeff_add,coeff_X_mul_zero,y1,y2,y3,f0,f1,f2,h0,h1,h2,h3,zero_add]

private lemma lowAll (k : ℕ) : Low (grow (extend a13 k)) (grow (extend b13 k)) := by
  induction k with
  | zero => exact initial
  | succ k ih => exact lowStep ih

private lemma hAtOne {n : ℕ} (A : Fin n → Fin n → Prop) :
    (H A univ).eval 1 = 0 := by
  rw [BonsaiLeaf.readH,eval_finsetSum]
  refine sum_eq_zero fun k _ => ?_
  by_cases z : k = 0
  · simp [z]
  · simp [z]

private lemma totalRead {n : ℕ} {A B : Fin n → Fin n → Prop}
    (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B) (d : ℕ) :
    (∑ i ∈ range (n+2), ((i:ℤ)-(d:ℤ)) * ((formDiff A B).coeff i).coeff 7) = 0 := by
  have hd : (formDiff A B).natDegree < n+2 := by
    apply Nat.lt_succ_of_le
    refine natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro i hi
    ext j
    rw [coeff_zero]
    exact BonsaiDeep.hookOutside ha hb (.inr (by omega))
  rw [BonsaiDeep.centeredRead _ hd]
  simp [formDiff,derivative_mul,hAtOne]

private lemma tailRead {n : ℕ} {A B : Fin n → Fin n → Prop}
    (hn : 2 ≤ n) (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (z0 : ((formDiff A B).coeff 0).coeff 7 = 0)
    (z1 : ((formDiff A B).coeff 1).coeff 7 = -1)
    (z2 : (formDiff A B).coeff 2 = 0)
    (z3 : (formDiff A B).coeff 3 = 0) (d : ℕ) :
    BonsaiPieces.moment (n+1) 7 d 4 (formDiff A B) = 1-(d:ℤ) := by
  have e : Ico 4 (n+2) = Icc 4 (n+1) := by
    ext i
    rw [mem_Ico,mem_Icc]
    omega
  have h := totalRead ha hb d
  rw [← sum_range_add_sum_Ico _ (show 4 ≤ n+2 by omega),e] at h
  have lo : (∑ i ∈ range 4, ((i:ℤ)-(d:ℤ)) * ((formDiff A B).coeff i).coeff 7) = (d:ℤ)-1 := by
    norm_num [sum_range_succ,z0,z1,z2,z3] <;> ring
  rw [lo] at h
  unfold BonsaiPieces.moment
  exact eq_of_sub_eq_zero (by linear_combination h)

end
end BonsaiShortGap

open BonsaiShortGap

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4600 in
open BonsaiWindow BonsaiLeaf Finset Polynomial in
open scoped Classical in
theorem bonsai_short_gap_depth_loss (k : ℕ) :
    ∃ A B : Fin (14+k) → Fin (14+k) → Prop,
      is_bonsai_ancestor_order A ∧ is_bonsai_ancestor_order B ∧
      {x | ∀ y, A x y → x=y}.ncard = 4 ∧ {x | ∀ y, B x y → x=y}.ncard = 3 ∧
      {z | {u | A u z}.ncard = 7+k}.ncard = {z | {u | B u z}.ncard = 7+k}.ncard ∧
      (formDiff A B).coeff 2 = 0 ∧ (formDiff A B).coeff 3 = 0 ∧
      BonsaiPieces.moment (14+k+1) 7 (7+k) 4 (formDiff A B) = -((k:ℤ)+6) := by
  obtain ⟨ga,na,la⟩ := extGood aGood k
  obtain ⟨gb,nb,lb⟩ := extGood bGood k
  obtain ⟨A,ha,ta,hA,dA⟩ := realize ga (n:=14+k) (by
    rw [na,show a13.n = 13 from rfl]; omega)
  obtain ⟨B,hb,tb,hB,dB⟩ := realize gb (n:=14+k) (by
    rw [nb,show b13.n = 13 from rfl]; omega)
  obtain ⟨_,_,_,_,h0,h1,h2,h3⟩ := lowAll k
  rw [← hA,← hB] at h0 h1 h2 h3
  have c0 : ((H A univ-H B univ).coeff 0).coeff 7 = 0 := by
    rw [h0]
    norm_num [offset,coeff_X_pow]
  have z0 : ((formDiff A B).coeff 0).coeff 7 = 0 := by
    rw [formDiff,sub_mul,one_mul,coeff_sub,coeff_X_mul_zero,coeff_sub,c0,coeff_zero,sub_zero]
  have z1 : ((formDiff A B).coeff 1).coeff 7 = -1 := by
    rw [formDiff,sub_mul,one_mul,coeff_sub,y1,h1,coeff_sub,c0,coeff_X_pow_self,zero_sub]
  have z2 : (formDiff A B).coeff 2 = 0 := by
    rw [formDiff,sub_mul,one_mul,coeff_sub,y2,h1,h2,sub_self]
  have z3 : (formDiff A B).coeff 3 = 0 := by
    rw [formDiff,sub_mul,one_mul,coeff_sub,y3,h2,h3,sub_self]
  refine ⟨A,B,ha,hb,ta.trans la,tb.trans lb,?_,z2,z3,?_⟩
  · rw [BonsaiLevels.read,BonsaiLevels.read]
    have e : ((derivative (BonsaiLeaf.form A univ)).eval 1).coeff 7 =
        ((derivative (BonsaiLeaf.form B univ)).eval 1).coeff 7 := by
      rw [coeff_sub,coeff_sub,sub_eq_zero] at c0
      rw [dA,dB,coeff_neg,coeff_neg,← hA,← hB,c0]
    rw [BonsaiDeep.formDerivative,BonsaiDeep.formDerivative,
      BonsaiDeep.singleRow A (by omega : 7 ≤ 14+k),BonsaiDeep.singleRow B (by omega : 7 ≤ 14+k),
      show 14+k-7 = 7+k by omega] at e
    exact_mod_cast e
  · rw [tailRead (by omega) ha hb z0 z1 z2 z3]
    push_cast
    ring
