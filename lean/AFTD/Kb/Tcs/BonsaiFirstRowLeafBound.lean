import AFTD.Prelude
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiForestRow
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.C

/-!
# bonsai_first_row_leaf_bound

Topic: combinatorics   Node: 24e1e7e2c4e8

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 in the formulation of Corollary 7.7. IN-2257. Experiment 67051. Adapted decomposition from bonsai_forest_rows_injective.

For equal-size induced forests U,V in two rooted orders, each with at most L leaves, take sample size m at most the common size and suppose all strictly higher unweighted forest rows are equal through that size. Each coefficient difference at m has absolute value at most 2^(4L+1). At a nonzero difference at exponent j, m+j is at most the forest size and m+j+L is at least the forest size.
-/

namespace BonsaiLeaf
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

abbrev Base := Polynomial ℤ
abbrev Plane := Polynomial Base
variable {p q : Plane} {a b k l D E : ℕ}
inductive Sparse : ℕ → ℕ → ℕ → Plane → Prop
  | atom (i j : ℕ) {k D : ℕ} (low : D ≤ i+j+k) (up : i+j ≤ D) :
      Sparse 0 k D (C (X^j) * X^i)
  | add {a k D : ℕ} {p q : Plane} (h : Sparse a k D p) (g : Sparse a k D q) :
      Sparse (a+1) k D (p+q)
  | sub {a k D : ℕ} {p q : Plane} (h : Sparse a k D p) (g : Sparse a k D q) :
      Sparse (a+1) k D (p-q)
  | relax {a b k D : ℕ} {p : Plane} (h : Sparse a k D p) (ab : a ≤ b) :
      Sparse b k D p

lemma Sparse.wider (h : Sparse a k D p) (kl : k ≤ l) : Sparse a l D p := by
  induction h with
  | atom i j low up => exact .atom _ _ (by omega) up
  | add _ _ x y => exact (x kl).add (y kl)
  | sub _ _ x y => exact (x kl).sub (y kl)
  | relax _ ab t => exact (t kl).relax ab

lemma Sparse.mul (h : Sparse a k D p) (g : Sparse b l E q) :
    Sparse (a+b) (k+l) (D+E) (p*q) := by
  induction h with
  | add _ _ x y =>
    rw [add_mul,Nat.succ_add]
    exact x.add y
  | sub _ _ x y =>
    rw [sub_mul,Nat.succ_add]
    exact x.sub y
  | relax _ u x => exact x.relax (Nat.add_le_add_right u _)
  | @atom i j k D h u =>
    rw [zero_add]
    induction g with
    | add _ _ x y => rw [mul_add]; exact x.add y
    | sub _ _ x y => rw [mul_sub]; exact x.sub y
    | relax _ v x => exact x.relax v
    | @atom s t l E v w =>
      have g := Sparse.atom (i+s) (j+t) (k:=k+l) (D:=D+E) (by omega) (by omega)
      rw [pow_add,map_mul,pow_add] at g
      convert g using 1
      ring

lemma Sparse.entry (h : Sparse a k D p) (i j : ℕ) :
    |(p.coeff i).coeff j| ≤ (2:ℤ)^a ∧
    ((p.coeff i).coeff j ≠ 0 → D ≤ i+j+k ∧ i+j ≤ D) := by
  induction h with
  | atom u v l m =>
    rw [coeff_C_mul_X_pow]
    by_cases e : i=u
    · subst i; rw [if_pos rfl,coeff_X_pow]
      by_cases g : j=v
      · subst j; simp [l,m]
      simp [g]
    simp [e]
  | @add a k D p q _ _ x y =>
    rw [coeff_add,coeff_add,pow_succ]
    refine ⟨(abs_add_le _ _).trans (by linarith [x.1,y.1]),fun z => ?_⟩
    by_cases b : (p.coeff i).coeff j = 0
    · rw [b,zero_add] at z; exact y.2 z
    exact x.2 b
  | @sub a k D p q _ _ x y =>
    rw [coeff_sub,coeff_sub,pow_succ]
    refine ⟨(abs_sub _ _).trans (by linarith [x.1,y.1]),fun z => ?_⟩
    by_cases b : (p.coeff i).coeff j = 0
    · rw [b,zero_sub] at z; exact y.2 (neg_ne_zero.mp z)
    exact x.2 b
  | relax _ ab t => exact ⟨t.1.trans (pow_le_pow_right₀ (by norm_num) ab),t.2⟩

def delta : Plane := X - C X
def residue (n : ℕ) : Plane := C ((X-1)*X^n)
lemma clear (k : ℕ) : Sparse k 0 k (delta^k) := by
  have h : Sparse 1 0 1 delta := by
    simpa [delta] using (Sparse.atom 1 0 (k:=0) (D:=1) le_rfl le_rfl).sub
      (Sparse.atom 0 1 le_rfl le_rfl)
  induction k with
  | zero => simpa using Sparse.atom 0 0 (k:=0) (D:=0) le_rfl le_rfl
  | succ k ih => rw [pow_succ]; exact ih.mul h
lemma border (n : ℕ) {l : ℕ} (p : 0<l) :
    Sparse l l (n+l) (delta^(l-1)*residue n) := by
  have h : Sparse 1 1 (n+1) (residue n) := by
    rw [residue,sub_mul,one_mul,←pow_succ',map_sub]
    simpa only [pow_zero,mul_one] using
      (Sparse.atom 0 (n+1) (k:=1) (D:=n+1) (by omega) (by omega)).sub
        (Sparse.atom 0 n (by omega) (by omega))
  have g := (clear (l-1)).mul h
  rw [show l-1+1=l by omega,show l-1+(n+1)=n+l by omega] at g
  exact g.wider p

def Enc (l n : ℕ) (F : Plane) :=
  0<l ∧ Sparse (4*l-3) l (n+l) (delta^l * F + delta^(l-1)*residue n)
lemma Enc.raw (h : Enc l D p) : Sparse (4*l-2) l (D+l) (delta^l*p) := by
  have z := h.1
  have t := h.2.sub ((border D z).relax (show l ≤ 4*l-3 by omega))
  rwa [add_sub_cancel_right,show 4*l-3+1=4*l-2 by omega] at t
lemma Enc.mul (h : Enc k D p) (g : Enc l E q) : Enc (k+l) (D+E) (p*q) := by
  have v := h.1
  have w := g.1
  have r := h.raw.mul g.raw
  rw [show D+k+(E+l)=D+E+(k+l) by omega,mul_mul_mul_comm,←pow_add,
      show 4*k-2+(4*l-2)=4*(k+l)-4 by omega] at r
  have t := r.add ((border (D+E) (show 0<k+l by omega)).relax (by omega))
  rw [show 4*(k+l)-4+1=4*(k+l)-3 by omega] at t
  exact ⟨by omega,t⟩
lemma pushAux (n : ℕ) (F : Plane) {l : ℕ} (v : 0<l) :
    delta^l * (X*F+residue n) + delta^(l-1)*residue (n+1) =
      X*(delta^l*F+delta^(l-1)*residue n) := by
  have e : delta^l = delta^(l-1)*delta := by rw [←pow_succ,Nat.sub_add_cancel v]
  rw [e]
  simp only [residue,pow_succ,map_mul,delta]
  ring
lemma Enc.push (h : Enc l D p) : Enc l (D+1) (X*p+residue D) := by
  refine ⟨h.1,?_⟩
  rw [pushAux _ _ h.1]
  have r : Sparse 0 0 1 X := by simpa using Sparse.atom 1 0 (k:=0) (D:=1) le_rfl le_rfl
  have g := r.mul h.2
  rwa [zero_add,zero_add,show 1+(D+l)=D+1+l by omega] at g
lemma start : Enc 1 0 1 := by
  refine ⟨by decide,?_⟩
  have h := (Sparse.atom 1 0 (k:=1) (D:=1) (by omega) le_rfl).sub
    (Sparse.atom 0 0 (by omega) (by omega))
  simpa [delta,residue,sub_add_sub_cancel] using h
lemma widen (h : Enc k D p) (kl : k ≤ l) :
    Sparse (4*l) l (D+l) (delta^l*p) := by
  have r := h.raw.mul (clear (l-k))
  rw [show D+k+(l-k)=D+l by omega,mul_right_comm,←pow_add,
    Nat.add_sub_of_le kl] at r
  exact (r.wider kl).relax (by omega)

variable {n : ℕ} {A B : Fin n → Fin n → Prop} {U V W T : Finset (Fin n)}

abbrev R := Base
abbrev P := Plane
def miss (A : Fin n → Fin n → Prop) (U S : Finset (Fin n)) :=
  U.filter fun x => ∀ y ∈ S, ¬ A x y
def term (A : Fin n → Fin n → Prop) (U S : Finset (Fin n)) : P :=
  (X-1)^S.card * C (X^(miss A U S).card)
def form (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) : P :=
  ∑ S ∈ U.powerset, term A U S
def rooted (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) : Prop :=
  ∃ r ∈ U, ∀ x ∈ U, A r x
def apart (A : Fin n → Fin n → Prop) (U W : Finset (Fin n)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ W, ¬ A x y ∧ ¬ A y x
def part (A : Fin n → Fin n → Prop) (U W : Finset (Fin n)) : Prop :=
  W ⊆ U ∧ rooted A W ∧ apart A W (U \ W)

theorem read_form (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :
    form A U = ∑ j ∈ range (U.card+1), (X-1)^j *
      C (bonsai_forest_row A U j) := by
  rw [form,sum_powerset]
  refine sum_congr rfl ?_
  intro j _
  rw [bonsai_forest_row,map_sum,mul_sum]
  refine sum_congr rfl ?_
  intro S hs
  rw [term,(mem_powersetCard.mp hs).2]
  rfl

theorem empty (A : Fin n → Fin n → Prop) : form A ∅ = 1 := by
  simp [form,term,miss]

theorem peel (hA : is_bonsai_ancestor_order A) (hu : U.Nonempty) :
    ∃ W, part A U W := by
  let D := fun x => U.filter (A x)
  obtain ⟨r,hr,hmax⟩ := exists_max_image U (fun x => (D x).card) hu
  have least (x : Fin n) (hx : x ∈ U) (h : A x r) : A r x := by
    by_contra hn
    have lt : D r ⊂ D x := by
      constructor
      · exact fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,
          hA.2.2.1 _ _ _ h (mem_filter.mp hy).2⟩
      · exact fun b => hn (mem_filter.mp (show x ∈ D r from
          b (mem_filter.mpr ⟨hx,hA.1 x⟩))).2
    exact (hmax x hx).not_gt (card_lt_card lt)
  refine ⟨D r,filter_subset _ _,⟨r,mem_filter.mpr ⟨hr,hA.1 _⟩,
    fun _ hx => (mem_filter.mp hx).2⟩,?_⟩
  intro x hx y hy
  have a := (mem_filter.mp hx).2
  obtain ⟨b,c⟩ := mem_sdiff.mp hy
  have e : ¬ A r y := fun p => c (mem_filter.mpr ⟨b,p⟩)
  refine ⟨fun p => e (hA.2.2.1 _ _ _ a p),fun p => ?_⟩
  exact e ((hA.2.2.2.2 r y x a p).elim id (least y b))

theorem mul_form (a : apart A U W) (d : Disjoint U W) :
    form A (U ∪ W) = form A U * form A W := by
  have un {S T : Finset (Fin n)} (s : S ⊆ U) (t : T ⊆ W) :
      (S ∪ T) ∩ U = S ∧ (S ∪ T) ∩ W = T := by
    constructor
    · ext x
      simp only [mem_union,mem_inter]
      exact ⟨fun h => h.1.resolve_right (fun p => disjoint_left.mp d h.2 (t p)),
        fun h => ⟨.inl h,s h⟩⟩
    · ext x
      simp only [mem_union,mem_inter]
      exact ⟨fun h => h.1.resolve_left (fun p => disjoint_left.mp d (s p) h.2),
        fun h => ⟨.inr h,t h⟩⟩
  unfold form
  rw [sum_mul_sum,← sum_product']
  symm
  refine sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨s,t⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp s) (mem_powerset.mp t))
  · intro p hp q hq he
    obtain ⟨s,t⟩ := mem_product.mp hp
    obtain ⟨u,v⟩ := mem_product.mp hq
    obtain ⟨e,f⟩ := un (mem_powerset.mp s) (mem_powerset.mp t)
    obtain ⟨g,h⟩ := un (mem_powerset.mp u) (mem_powerset.mp v)
    rw [he] at e f
    exact Prod.ext (e.symm.trans g) (f.symm.trans h)
  · intro S hs
    refine ⟨(S ∩ U,S ∩ W),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩,?_⟩
    exact (inter_union_distrib_left _ _ _).symm.trans (inter_eq_left.mpr (mem_powerset.mp hs))
  · rintro ⟨S,T⟩ hp
    have s : S ⊆ U := mem_powerset.mp (mem_product.mp hp).1
    have t : T ⊆ W := mem_powerset.mp (mem_product.mp hp).2
    have ds : Disjoint S T := d.mono s t
    have dm : Disjoint (miss A U S) (miss A W T) :=
      d.mono (filter_subset _ _) (filter_subset _ _)
    have eq : miss A (U ∪ W) (S ∪ T) = miss A U S ∪ miss A W T := by
      ext x
      simp only [miss,mem_filter,mem_union]
      constructor
      · rintro ⟨hx|hx,h⟩
        · exact .inl ⟨hx,fun y hy => h y (.inl hy)⟩
        · exact .inr ⟨hx,fun y hy => h y (.inr hy)⟩
      · rintro (⟨hx,h⟩|⟨hx,h⟩)
        · exact ⟨.inl hx,fun y hy => hy.elim (h y) (fun z => (a x hx y (t z)).1)⟩
        · exact ⟨.inr hx,fun y hy => hy.elim (fun z => (a y (s z) x hx).2) (h y)⟩
    simp only [term,eq,card_union_of_disjoint dm,card_union_of_disjoint ds,pow_add,map_mul]
    ring

theorem part_form (h : part A U W) :
    form A U = form A W * form A (U \ W) := by
  simpa only [union_sdiff_of_subset h.1] using
    mul_form h.2.2 (disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hy).2 hx)

theorem tree_form (hA : is_bonsai_ancestor_order A) {r : Fin n} (hr : r ∈ U)
    (hh : ∀ x ∈ U, A r x) :
    form A U = X * form A (U.erase r) + C ((X-1) * X^(U.erase r).card) := by
  let S := U.erase r
  have rn : r ∉ S := notMem_erase _ _
  have eq : insert r S = U := insert_erase hr
  have sub : S ⊆ U := erase_subset _ _
  have up (x : Fin n) (hx : x ∈ S) : ¬ A x r :=
    fun p => (mem_erase.mp hx).1 (hA.2.1 _ _ p (hh x (sub hx)))
  have ins : ∑ T ∈ S.powerset, term A U (insert r T) = (X-1)*form A S := by
    rw [form,mul_sum]
    refine sum_congr rfl fun T ht => ?_
    have hT := mem_powerset.mp ht
    have m : miss A U (insert r T) = miss A S T := by
      ext x
      simp only [miss,mem_filter,mem_insert]
      constructor
      · rintro ⟨hx,h⟩
        exact ⟨mem_erase.mpr ⟨fun e => h r (.inl rfl) (e ▸ hA.1 x),hx⟩,
          fun y hy => h y (.inr hy)⟩
      · rintro ⟨hx,h⟩
        refine ⟨sub hx,?_⟩
        rintro y (rfl|hy)
        · exact up _ hx
        · exact h y hy
    rw [term,term,m,card_insert_of_notMem (fun h => rn (hT h)),pow_succ]
    ring
  have diff : (∑ T ∈ S.powerset, term A U T) - form A S =
      C ((X-1) * X^S.card) := by
    rw [form,← sum_sub_distrib,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · have c : U.card = S.card+1 := by rw [← eq,card_insert_of_notMem rn]
      simp [term,miss,c,pow_succ]
      ring
    intro T ht ne
    have hT := mem_powerset.mp ht
    obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr ne
    have m : miss A U T = miss A S T := by
      ext x
      simp only [miss,mem_filter]
      exact ⟨fun h => ⟨mem_erase.mpr ⟨fun e => h.2 v hv (e.symm ▸ hh v (sub (hT hv))),h.1⟩,h.2⟩,
        fun h => ⟨sub h.1,h.2⟩⟩
    rw [term,term,m,sub_self]
  have co : U.powerset = (insert r S).powerset := congrArg powerset eq.symm
  change form A U = X * form A S + C ((X-1) * X^S.card)
  rw [form,co,sum_powerset_insert rn,ins,sub_eq_iff_eq_add.mp diff]
  ring

def tips (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :=
  U.filter fun x => ∀ y ∈ U, A x y → x=y

lemma tipPart (e : part A U W) :
    (tips A U).card = (tips A W).card + (tips A (U \ W)).card := by
  have s : tips A U = tips A W ∪ tips A (U \ W) := by
    ext x
    simp only [tips,mem_union,mem_filter]
    constructor
    · rintro ⟨hx,h⟩
      by_cases u : x ∈ W
      · exact .inl ⟨u,fun _ hy => h _ (e.1 hy)⟩
      exact .inr ⟨mem_sdiff.mpr ⟨hx,u⟩,fun _ hy => h _ (mem_sdiff.mp hy).1⟩
    rintro (⟨hx,h⟩ | ⟨hx,h⟩)
    · refine ⟨e.1 hx,fun y hy b => h y ?_ b⟩
      by_contra k
      exact (e.2.2 _ hx y (mem_sdiff.mpr ⟨hy,k⟩)).1 b
    refine ⟨(mem_sdiff.mp hx).1,fun y hy b => h y (mem_sdiff.mpr ⟨hy,?_⟩) b⟩
    exact fun k => (e.2.2 _ k _ hx).2 b
  rw [s,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ h g => (mem_sdiff.mp (mem_filter.mp g).1).2 (mem_filter.mp h).1

lemma tipStep (ha : is_bonsai_ancestor_order A) {r : Fin n} (_hr : r ∈ U)
    (h : ∀ x ∈ U, A r x) (htip : (U.erase r).Nonempty) :
    tips A U = tips A (U.erase r) := by
  ext x
  simp only [tips,mem_filter,mem_erase]
  constructor
  · obtain ⟨t,ht⟩ := htip
    obtain ⟨ne,b⟩ := mem_erase.mp ht
    rintro ⟨hx,g⟩
    exact ⟨⟨by rintro rfl; exact ne (g t b (h t b)).symm,hx⟩,fun _ hy => g _ hy.2⟩
  rintro ⟨⟨a,b⟩,g⟩
  refine ⟨b,fun y hy z => g y ⟨?_,hy⟩ z⟩
  rintro rfl
  exact a (ha.2.1 _ _ z (h _ b))

lemma shape (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) (u : U.Nonempty) :
    Enc (tips A U).card U.card (form A U) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    obtain ⟨W,h⟩ := peel ha u
    obtain ⟨r,hr,f⟩ := h.2.1
    by_cases e : W=U
    · subst W
      have c : U.card = (U.erase r).card+1 := (card_erase_add_one hr).symm
      rw [tree_form ha hr f,c]
      rcases (U.erase r).eq_empty_or_nonempty with v|v
      · have l : U = {r} := by rw [←insert_erase hr,v]; rfl
        have t : tips A U = {r} := by rw [l]; simp [tips]
        rw [v,t,card_singleton,empty]
        exact start.push
      rw [tipStep ha hr f v]
      exact (ih _ (erase_ssubset hr) v).push
    have dj : Disjoint W (U \ W) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
    have c := card_union_of_disjoint dj
    rw [union_sdiff_of_subset h.1] at c
    rw [tipPart h,c,part_form h]
    have l : W ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨h.1,e⟩
    have v : (U \ W).Nonempty := by
      have := card_lt_card l
      exact card_pos.mp (by omega)
    exact (ih _ l ⟨r,hr⟩).mul
      (ih _ ⟨sdiff_subset,fun b => (mem_sdiff.mp (b (h.1 hr))).2 hr⟩ v)

lemma code (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) (hl : (tips A U).card ≤ l) :
    Sparse (4*l) l (U.card+l) (delta^l * form A U) := by
  rcases U.eq_empty_or_nonempty with e|u
  · rw [e,empty,mul_one,card_empty,zero_add]
    exact ((clear l).wider (Nat.zero_le l)).relax (by omega)
  exact widen (shape ha U u) hl

lemma readLead {m : ℕ} (hm : m ≤ U.card) (size : U.card=V.card)
    (h : ∀ i, m < i → i ≤ U.card → bonsai_forest_row A U i = bonsai_forest_row B V i) (l : ℕ) :
    (delta^l * form A U - delta^l * form B V).coeff (l+m) =
      bonsai_forest_row A U m - bonsai_forest_row B V m := by
  have de (l : ℕ) : (delta^l).natDegree=l := by rw [delta,natDegree_pow,natDegree_X_sub_C,mul_one]
  have df (m : ℕ) : ((X-1:Plane)^m).natDegree=m := by
    rw [natDegree_pow,show (X-1:Plane).natDegree=1 by simpa using natDegree_X_sub_C (1:Base),mul_one]
  rw [read_form,read_form,←size,←mul_sub,←sum_sub_distrib,mul_sum,finsetSum_coeff,
    sum_eq_single_of_mem m (mem_range.mpr (by omega))]
  · rw [←mul_sub,←map_sub,←mul_assoc,coeff_mul_C]
    have e := ((monic_X_sub_C (X:Base)).pow l).coeff_natDegree
    change (delta^l).coeff (delta^l).natDegree = 1 at e
    rw [de] at e
    have z : (X-1:Plane).Monic := by simpa using monic_X_sub_C (1:Base)
    have f := (z.pow m).coeff_natDegree
    rw [df] at f
    rw [coeff_mul_add_eq_of_natDegree_le (de l).le (df m).le,e,f,one_mul,one_mul]
  intro i hi ne
  rcases lt_or_gt_of_ne ne with a|a
  · rw [←mul_sub,←map_sub,←mul_assoc,coeff_mul_C,coeff_eq_zero_of_natDegree_lt,zero_mul]
    exact lt_of_le_of_lt (natDegree_mul_le_of_le (de l).le (df i).le) (by omega)
  rw [h i a (Nat.lt_succ_iff.mp (mem_range.mp hi)),sub_self,mul_zero,coeff_zero]

lemma first {m : ℕ} (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (hl : (tips A U).card ≤ l) (hr : (tips B V).card ≤ l)
    (hm : m ≤ U.card) (size : U.card=V.card)
    (h : ∀ i, m < i → i ≤ U.card → bonsai_forest_row A U i = bonsai_forest_row B V i)
    (j : ℕ) :
    let d := (bonsai_forest_row A U m).coeff j - (bonsai_forest_row B V m).coeff j
    |d| ≤ (2:ℤ)^(4*l+1) ∧ (d≠0 → U.card ≤ m+j+l ∧ m+j ≤ U.card) := by
  have p := code ha U hl
  have q := code hb V hr
  rw [←size] at q
  have z := (p.sub q).entry (l+m) j
  rw [readLead hm size h,coeff_sub] at z
  exact ⟨z.1,fun e => by have t := z.2 e; omega⟩
end
end BonsaiLeaf

theorem bonsai_first_row_leaf_bound {n L m : ℕ} {A B : Fin n → Fin n → Prop}
    (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    {U V : Finset (Fin n)} (size : U.card = V.card)
    (p : {x | x ∈ U ∧ ∀ y ∈ U, A x y → x=y}.ncard ≤ L)
    (q : {x | x ∈ V ∧ ∀ y ∈ V, B x y → x=y}.ncard ≤ L)
    (hm : m ≤ U.card)
    (h : ∀ i, m < i → i ≤ U.card → bonsai_forest_row A U i = bonsai_forest_row B V i)
    (j : ℕ) :
    let d := (bonsai_forest_row A U m).coeff j - (bonsai_forest_row B V m).coeff j
    |d| ≤ (2:ℤ)^(4*L+1) ∧ (d≠0 → U.card ≤ m+j+L ∧ m+j ≤ U.card) := by
  have t (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :
      {x | x ∈ U ∧ ∀ y ∈ U, A x y → x=y}.ncard = (BonsaiLeaf.tips A U).card := by
    rw [←Set.ncard_coe_finset]
    congr 1; ext; simp [BonsaiLeaf.tips]
  rw [t] at p q
  exact BonsaiLeaf.first ha hb p q hm size h j
