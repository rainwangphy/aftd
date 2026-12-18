import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.Support

/-!
# bonsai_sparse_hook_difference

Topic: combinatorics   Node: acdbd78584d0

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 in the formulation of Corollary 7.7. IN-2257. Experiments 67051, 67054. Combines the first difference in bonsai_uniform_path_window and bonsai_first_row_leaf_bound.

Suppose two inclusive rooted ancestor orders on Fin n have at most L leaves each, and all their raw hook rows above some positive order m≤n agree up to order n. The difference of the two rows at m has at most 2L(L+1) nonzero coefficients, and the absolute value of every coefficient is at most 2L times 2^(4L).
-/

namespace BonsaiLeaf
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
variable {n : ℕ} {A B : Fin n → Fin n → Prop} {U W : Finset (Fin n)}

def site (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (v : Fin n) :=
  ∑ T ∈ U.powerset, if T=∅ then (0:Plane) else
    if ∀ y ∈ T, A v y then term A U T else 0
def H (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :=
  ∑ v ∈ U, site A U v
def blank (n : ℕ) : Plane := C (X^n)
def J (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :=
  (X-1)*H A U - X*(form A U - blank U.card)

lemma enlarge {v : Fin n} (s : U ⊆ W) (h : ∀ y ∈ W, A v y → y ∈ U) :
    site A W v = ∑ T ∈ U.powerset, if T=∅ then (0:Plane) else
      if ∀ y ∈ T, A v y then term A W T else 0 := by
  symm
  refine sum_subset (powerset_mono.mpr s) ?_
  intro T ht ne
  have a : ¬ ∀ y ∈ T, A v y := fun g =>
    ne (mem_powerset.mpr (fun y hy => h y (mem_powerset.mp ht hy) (g y hy)))
  simp [a]

lemma Hside (a : apart A U W) (d : Disjoint U W) (v : Fin n) (hv : v ∈ U) :
    site A (U ∪ W) v = blank W.card * site A U v := by
  rw [enlarge (U:=U) subset_union_left (fun y hy e =>
    (mem_union.mp hy).resolve_right (fun t => (a v hv y t).1 e)),site,Finset.mul_sum]
  refine sum_congr rfl fun T ht => ?_
  have eq : miss A (U ∪ W) T = miss A U T ∪ W := by
    ext x
    simp only [miss,mem_filter,mem_union]
    constructor
    · rintro ⟨h|h,e⟩
      · exact .inl ⟨h,e⟩
      exact .inr h
    rintro (⟨h,e⟩|h)
    · exact ⟨.inl h,e⟩
    exact ⟨.inr h,fun y hy => (a y (mem_powerset.mp ht hy) x h).2⟩
  split_ifs <;> try simp only [mul_zero]
  have dm : Disjoint (miss A U T) W := d.mono_left (filter_subset _ _)
  rw [term,term,eq,card_union_of_disjoint dm,
    pow_add,map_mul,blank]
  ring

lemma Hsum (a : apart A U W) (d : Disjoint U W) :
    H A (U ∪ W) = blank W.card * H A U + blank U.card * H A W := by
  rw [H,sum_union d,H,H,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · exact sum_congr rfl (Hside a d)
  rw [union_comm]
  exact sum_congr rfl (Hside (fun _ hx _ hy => (a _ hy _ hx).symm) d.symm)

lemma Hroot (ha : is_bonsai_ancestor_order A) {r : Fin n} (hr : r ∈ U)
    (top : ∀ x ∈ U, A r x) :
    H A U = form A U - blank U.card + H A (U.erase r) := by
  have eq : site A U r = form A U - blank U.card := by
    have e (T : Finset (Fin n)) (h : T ∈ U.powerset) :
        (if T=∅ then (0:Plane) else if ∀ y ∈ T, A r y then term A U T else 0) =
          term A U T - if T=∅ then blank U.card else 0 := by
      by_cases b : T=∅
      · simp [b,blank,term,miss]
      rw [if_neg b,if_pos (show ∀ y ∈ T, A r y from fun y hy => top y (mem_powerset.mp h hy)),if_neg b,sub_zero]
    rw [site,sum_congr rfl e,sum_sub_distrib]
    simp [form]
  rw [H,←add_sum_erase _ _ hr,eq,H]
  congr 1
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨ne,hv⟩ := mem_erase.mp hv
  rw [enlarge (erase_subset r U) (fun y hy h => mem_erase.mpr
    ⟨fun b => ne (ha.2.1 _ _ (b ▸ h) (top _ hv)),hy⟩),site]
  refine sum_congr rfl fun T ht => ?_
  by_cases e : T=∅
  · simp [e]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr e
  have u : miss A U T = miss A (U.erase r) T := by
    ext z
    simp only [miss,mem_filter,mem_erase]
    exact ⟨fun p => ⟨⟨fun g => p.2 x hx (g.symm ▸ top _ (mem_erase.mp
      (mem_powerset.mp ht hx)).2),p.1⟩,p.2⟩,fun p => ⟨p.1.2,p.2⟩⟩
  simp only [term,u]

lemma Jroot (ha : is_bonsai_ancestor_order A) {r : Fin n} (hr : r ∈ U)
    (top : ∀ x ∈ U, A r x) : J A U = J A (U.erase r) - (X-1)*blank (U.erase r).card := by
  rw [J,J,Hroot ha hr top,tree_form ha hr top]
  have e : U.card=(U.erase r).card+1 := (card_erase_add_one hr).symm
  rw [e]
  simp only [blank,pow_succ,map_mul,map_sub,map_one]
  ring
lemma Jsum (a : apart A U W) (d : Disjoint U W) :
    J A (U ∪ W) = blank W.card * J A U + blank U.card * J A W -
      X * ((form A U - blank U.card)*(form A W - blank W.card)) := by
  rw [J,J,J,Hsum a d,mul_form a d,card_union_of_disjoint d]
  simp only [blank,pow_add,map_mul]
  ring

lemma readH (A : Fin n → Fin n → Prop) :
    H A univ = ∑ j ∈ range (n+1), (X-1)^j * C (if j=0 then 0 else bonsai_hook_row A j) := by
  unfold H site
  rw [sum_comm,sum_powerset,card_univ,Fintype.card_fin]
  refine sum_congr rfl fun j hj => ?_
  by_cases e : j=0
  · simp [e]
  rw [if_neg e,bonsai_hook_row,map_sum,mul_sum]
  refine sum_congr rfl fun T ht => ?_
  have u := (mem_powersetCard.mp ht).2
  have ne : T≠∅ := fun h => e (u.symm.trans (by rw [h,card_empty]))
  simp only [ne,if_false,←sum_filter,sum_const,nsmul_eq_mul,term,u,map_mul,map_natCast,miss]
  ring_nf
  congr 7

lemma highest {m : ℕ} (hm : 0 < m) (mn : m ≤ n)
    (h : ∀ i, m < i → i ≤ n → bonsai_hook_row A i = bonsai_hook_row B i) (l : ℕ) :
    (delta^l * ((X-1)*H A univ) - delta^l * ((X-1)*H B univ)).coeff (l+(m+1)) =
      bonsai_hook_row A m - bonsai_hook_row B m := by
  have de (l : ℕ) : (delta^l).natDegree=l := by rw [delta,natDegree_pow,natDegree_X_sub_C,mul_one]
  have df (m : ℕ) : ((X-1:Plane)^m).natDegree=m := by
    rw [natDegree_pow,show (X-1:Plane).natDegree=1 by simpa using natDegree_X_sub_C (1:Base),mul_one]
  rw [readH,readH,←mul_sub,←mul_sub,←sum_sub_distrib,mul_sum,mul_sum,finsetSum_coeff,
    sum_eq_single_of_mem m (mem_range.mpr (by omega))]
  · rw [if_neg hm.ne',if_neg hm.ne',←mul_sub,←map_sub,←mul_assoc (X-1),←pow_succ',←mul_assoc,coeff_mul_C]
    have e := ((monic_X_sub_C (X:Base)).pow l).coeff_natDegree
    change (delta^l).coeff (delta^l).natDegree = 1 at e
    rw [de] at e
    have z : (X-1:Plane).Monic := by simpa using monic_X_sub_C (1:Base)
    have f := (z.pow (m+1)).coeff_natDegree
    rw [df] at f
    rw [coeff_mul_add_eq_of_natDegree_le (de l).le (df (m+1)).le,e,f,one_mul,one_mul]
  intro i hi ne
  rcases lt_or_gt_of_ne ne with a|a
  · rw [←mul_sub,←map_sub,←mul_assoc (X-1),←pow_succ',←mul_assoc,coeff_mul_C,
      coeff_eq_zero_of_natDegree_lt,zero_mul]
    exact lt_of_le_of_lt (natDegree_mul_le_of_le (de l).le (df (i+1)).le) (by omega)
  rw [h i a (Nat.lt_succ_iff.mp (mem_range.mp hi)),sub_self,mul_zero,mul_zero,coeff_zero]

variable {p q : Plane} {a b l k D E u v : ℕ}
inductive Bands (a k : ℕ) : ℕ → Plane → Prop
  | zero : Bands a k 0 0
  | single {D : ℕ} {p : Plane} (s : Sparse a k D p) : Bands a k 1 p
  | add {u v : ℕ} {p q : Plane} (h : Bands a k u p) (g : Bands a k v q) :
      Bands a k (u+v) (p+q)
  | sub {u v : ℕ} {p q : Plane} (h : Bands a k u p) (g : Bands a k v q) :
      Bands a k (u+v) (p-q)
  | extra {u v : ℕ} {p : Plane} (h : Bands a k u p) (e : u ≤ v) : Bands a k v p

lemma Bands.spend (h : Bands a k u p) (ab : a ≤ b) (kl : k ≤ l) :
    Bands b l u p := by
  induction h with
  | zero => exact .zero
  | single s => exact .single ((s.relax ab).wider kl)
  | add _ _ x y => exact .add x y
  | sub _ _ x y => exact .sub x y
  | extra _ e z => exact .extra z e
lemma Bands.mul (h : Bands a k u p) (s : Sparse b l E q) :
    Bands (a+b) (k+l) u (p*q) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | single r => exact .single (r.mul s)
  | add _ _ x y => rw [add_mul]; exact .add x y
  | sub _ _ x y => rw [sub_mul]; exact .sub x y
  | extra _ e z => exact .extra z e

lemma Bands.num (h : Bands a k u p) (i : ℕ) :
    (p.coeff i).support.card ≤ u*(k+1) := by
  have join {f g r : Base} (h : ∀ j, f.coeff j=0 → g.coeff j=0 → r.coeff j=0)
      {v w : ℕ} (x : f.support.card ≤ v*(k+1)) (y : g.support.card ≤ w*(k+1)) :
      r.support.card ≤ (v+w)*(k+1) := by
    have s : r.support ⊆ f.support ∪ g.support := by
      intro j hj
      by_contra bad
      simp only [mem_union,mem_support_iff,ne_eq,not_or,not_not] at bad
      exact mem_support_iff.mp hj (h j bad.1 bad.2)
    rw [add_mul]
    exact (card_le_card s).trans ((card_union_le _ _).trans (Nat.add_le_add x y))
  induction h with
  | zero => simp
  | @single D p s =>
    have t : (p.coeff i).support ⊆ Icc (D-i-k) (D-i) := by
      intro j hj
      have e := (s.entry i j).2 (mem_support_iff.mp hj)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    refine (card_le_card t).trans ?_
    rw [Nat.card_Icc,one_mul]; omega
  | add _ _ x y =>
    rw [coeff_add]
    exact join (fun j a b => by rw [coeff_add,a,b,zero_add]) x y
  | sub _ _ x y =>
    rw [coeff_sub]
    exact join (fun j a b => by rw [coeff_sub,a,b,sub_self]) x y
  | extra _ e z => exact z.trans (Nat.mul_le_mul_right _ e)

lemma Bands.valBound (h : Bands a k u p) (i j : ℕ) :
    |(p.coeff i).coeff j| ≤ (u:ℤ)*2^a := by
  induction h with
  | zero => simp
  | single s => simpa using (s.entry i j).1
  | add _ _ x y =>
    rw [coeff_add,coeff_add,Nat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add x y)
  | sub _ _ x y =>
    rw [coeff_sub,coeff_sub,Nat.cast_add,add_mul]
    exact (abs_sub _ _).trans (add_le_add x y)
  | extra _ e z => exact z.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast e) (by positivity))

lemma blankCode (D : ℕ) : Sparse 0 0 D (blank D) := by
  simpa [blank] using Sparse.atom 0 D (k:=0) (D:=D) (by omega) (by omega)
lemma variableCode : Sparse 0 0 1 X := by
  simpa using Sparse.atom 1 0 (k:=0) (D:=1) le_rfl le_rfl

lemma Enc.shifted (s : Enc l D p) :
    Sparse (4*l-1) l (D+l) (delta^l * (p-blank D)) := by
  have v := s.1
  have u := (clear l).mul (blankCode D)
  rw [Nat.add_comm l D] at u
  have h := s.raw.sub ((u.wider (Nat.zero_le l)).relax (by omega))
  rwa [show 4*l-2+1=4*l-1 by omega,←mul_sub] at h

def fine (l : ℕ) (p : Plane) := Bands (4*l) l (l-1) (delta^l * p)
lemma fine.empty (l : ℕ) : fine l 0 := by
  rw [fine,mul_zero]
  exact Bands.zero.extra (Nat.zero_le _)
lemma fine.lift (h : fine k p) (l D : ℕ) :
    Bands (4*(k+l)) (k+l) (k-1) (delta^(k+l)*(blank D*p)) := by
  unfold fine at h
  have f := h.mul ((clear l).mul (blankCode D))
  rw [show (delta^k*p)*(delta^l*blank D)=delta^(k+l)*(blank D*p) by rw [pow_add]; ring] at f
  exact f.spend (by omega) (by omega)
lemma merge (u : Enc k D p) (w : Enc l E q)
    {r s : Plane} (a : fine k r) (b : fine l s) :
    fine (k+l) (blank E*r + blank D*s - X*((p-blank D)*(q-blank E))) := by
  have v := u.1
  have t := w.1
  have c := (u.shifted.mul w.shifted).mul variableCode
  rw [show (delta^k*(p-blank D)*(delta^l*(q-blank E)))*X =
    delta^(k+l)*(X*((p-blank D)*(q-blank E))) by rw [pow_add]; ring] at c
  have g := b.lift k D
  rw [Nat.add_comm l k] at g
  have f := ((a.lift l E).add g).sub (.single ((c.relax (by omega)).wider (by omega)))
  rw [show k-1+(l-1)+1=k+l-1 by omega] at f
  rw [fine,mul_sub,mul_add (delta^(k+l))]
  exact f
lemma certify (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) (h : U.Nonempty) :
    ∃ c : Base, fine (tips A U).card (J A U + (X-1)*C c) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    obtain ⟨W,w⟩ := peel ha h
    obtain ⟨r,hr,f⟩ := w.2.1
    by_cases e : W=U
    · subst W
      rw [Jroot ha hr f]
      rcases (U.erase r).eq_empty_or_nonempty with v|v
      · refine ⟨1,?_⟩
        rw [v,show J A ∅ = 0 by simp [J,H,empty,blank],card_empty,blank,pow_zero,sub_add_cancel]
        exact fine.empty _
      obtain ⟨c,g⟩ := ih _ (erase_ssubset hr) v
      refine ⟨X^(U.erase r).card + c,?_⟩
      rw [tipStep ha hr f v,blank,map_add,mul_add (X-1),←add_assoc,sub_add_cancel]
      exact g
    have l : W ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨w.1,e⟩
    have g : U \ W ⊂ U := ⟨sdiff_subset,fun b => (mem_sdiff.mp (b (w.1 hr))).2 hr⟩
    have v : (U \ W).Nonempty := by
      have := card_lt_card l
      rw [←card_pos,card_sdiff_of_subset w.1]
      omega
    obtain ⟨c,cc⟩ := ih _ l ⟨r,hr⟩
    obtain ⟨b,bb⟩ := ih _ g v
    have a := merge (shape ha W ⟨r,hr⟩) (shape ha _ v) cc bb
    have dj : Disjoint W (U \ W) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
    have z := Jsum w.2.2 dj
    rw [union_sdiff_of_subset w.1] at z
    refine ⟨X^(U \ W).card*c + X^W.card*b,?_⟩
    rw [z,tipPart w]
    simp only [blank,map_add,map_mul] at a ⊢
    convert a using 1
    ring

lemma whole (ha : is_bonsai_ancestor_order A) (kn : (tips A univ).card ≤ l) :
    ∃ c : Base, Bands (4*l) l l (delta^l * ((X-1)*H A univ + (X-1)*C c)) := by
  obtain ⟨r,_⟩ := ha.2.2.2.1
  have u : (univ : Finset (Fin n)).Nonempty := ⟨r,mem_univ _⟩
  have s := shape ha univ u
  have k := s.1
  obtain ⟨c,g⟩ := certify ha univ u
  refine ⟨c,?_⟩
  unfold fine at g
  have f := s.shifted.mul variableCode
  rw [Nat.add_zero,Nat.add_zero,mul_assoc,mul_comm _ X] at f
  let d := (tips A univ).card
  have t := g.add (.single (f.relax (by omega)))
  change Bands (4*d) d (d-1+1) _ at t
  rw [←mul_add,J,add_right_comm,sub_add_cancel,Nat.sub_add_cancel k] at t
  have b := t.mul (clear (l-d))
  rw [mul_right_comm,←pow_add,show d+(l-d)=l by unfold d; omega] at b
  exact (b.spend (by unfold d; omega) (by omega)).extra kn

lemma project (c : Base) (p : Plane) (l : ℕ) {m : ℕ} (hm : 0 < m) :
    (delta^l * (p+(X-1)*C c)).coeff (l+(m+1)) = (delta^l * p).coeff (l+(m+1)) := by
  rw [mul_add,coeff_add,←mul_assoc,coeff_mul_C,coeff_eq_zero_of_natDegree_lt (p:=delta^l * (X-1)),zero_mul,add_zero]
  have de : (delta^l).natDegree=l := by rw [delta,natDegree_pow,natDegree_X_sub_C,mul_one]
  have df : (X-1:Plane).natDegree=1 := by simpa using natDegree_X_sub_C (1:Base)
  exact lt_of_le_of_lt (natDegree_mul_le_of_le de.le df.le) (by omega)

end
end BonsaiLeaf

theorem bonsai_sparse_hook_difference {n L m : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (p : {x | ∀ y, A x y → x=y}.ncard ≤ L)
    (q : {x | ∀ y, B x y → x=y}.ncard ≤ L)
    (hm : 0 < m) (mn : m ≤ n)
    (h : ∀ i, m < i → i ≤ n → bonsai_hook_row A i = bonsai_hook_row B i) :
    let f := bonsai_hook_row A m - bonsai_hook_row B m
    f.support.card ≤ 2*L*(L+1) ∧
      ∀ j, |f.coeff j| ≤ (2:ℤ)*L*2^(4*L) := by
  have t (A : Fin n → Fin n → Prop) :
      {x | ∀ y, A x y → x=y}.ncard = (BonsaiLeaf.tips A Finset.univ).card := by
    rw [←Set.ncard_coe_finset]
    congr 1; ext; simp [BonsaiLeaf.tips]
  rw [t] at p q
  obtain ⟨a,x⟩ := BonsaiLeaf.whole hA p
  obtain ⟨b,y⟩ := BonsaiLeaf.whole hB q
  have r := x.sub y
  have g := r.num (L+(m+1))
  have v := r.valBound (L+(m+1))
  simp only [Polynomial.coeff_sub,BonsaiLeaf.project _ _ L hm] at g v
  rw [←Polynomial.coeff_sub,BonsaiLeaf.highest hm mn h L] at g
  simp only [←Polynomial.coeff_sub,BonsaiLeaf.highest hm mn h L] at v
  rw [←two_mul] at g v
  exact ⟨g,by simpa only [Nat.cast_mul,Nat.cast_ofNat] using v⟩
