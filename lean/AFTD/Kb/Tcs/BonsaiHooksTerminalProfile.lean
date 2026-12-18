import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiHooksTerminalResidue
import AFTD.Kb.Tcs.BonsaiTerminalProduct
import AFTD.Kb.Tcs.BonsaiSignedTerminalProduct
import AFTD.Kb.Tcs.BonsaiHookNextCounts
import AFTD.Kb.Tcs.BonsaiFringePacking
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiHookTwoSizes
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.BonsaiHookExcessBound
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.M

/-!
# bonsai_hooks_terminal_profile

Topic: combinatorics   Node: f03c598821d6

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Consequence sought from bonsai_hooks_terminal_residue, experiment 66090.

Let q be positive, n exceed q(q+1), and n be divisible by all integers from 1 through q. In two rooted orders of size n suppose all proper descendant subtrees have size strictly less than n−2q. Equality of the hook moments at deficits zero through 2q forces equality, for each r from 1 through q+1, of the numbers of subtrees of size r containing exactly one leaf.
-/

namespace BonsaiTerminalProfile
open Finset Polynomial
open scoped Classical
noncomputable section
variable {n k j e : ℕ} {A : Fin n → Fin n → Prop}
private abbrev D (A : Fin n → Fin n → Prop) := bonsai_descendants A
private abbrev leaves (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :=
  U.filter fun x => (D A x).card = 1
private def hull (A : Fin n → Fin n → Prop) (S : Finset (Fin n)) :=
  univ.filter fun y => ∃ z ∈ S, A y z
private def tips (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :=
  U.filter fun y => ∀ z ∈ U, A y z → y = z
private def strict (A : Fin n → Fin n → Prop) (x : Fin n) :=
  (D (fun y z => A z y) x).erase x

private theorem self (hA : is_bonsai_ancestor_order A) (x : Fin n) :
    x ∈ D A x := (bonsai_descendants_mem _ _ _).mpr (hA.1 _)

private theorem has_tip (hA : is_bonsai_ancestor_order A)
    {U : Finset (Fin n)} {x : Fin n} (hx : x ∈ U) :
    ∃ y ∈ tips A U, A x y := by
  obtain ⟨y,hy,hh⟩ := exists_min_image (U ∩ D A x) (fun z => (D A z).card)
    ⟨x,mem_inter.mpr ⟨hx,self hA _⟩⟩
  obtain ⟨hu,hd⟩ := mem_inter.mp hy
  refine ⟨y,mem_filter.mpr ⟨hu,?_⟩,(bonsai_descendants_mem _ _ _).mp hd⟩
  intro z hz hyz
  apply bonsai_descendants_injective hA
  symm
  exact eq_of_subset_of_card_le (bonsai_descendants_nested hA hyz)
    (hh z (mem_inter.mpr ⟨hz,bonsai_descendants_nested hA
      ((bonsai_descendants_mem _ _ _).mp hd) ((bonsai_descendants_mem _ _ _).mpr hyz)⟩))

private theorem leaf_below (hA : is_bonsai_ancestor_order A) (x : Fin n) :
    ∃ y ∈ leaves A (D A x), A x y := by
  obtain ⟨y,hy,hxy⟩ := has_tip hA (mem_univ x)
  have one : D A y = {y} := by
    ext z
    rw [mem_singleton]
    constructor
    · intro h
      exact ((mem_filter.mp hy).2 z (mem_univ _) ((bonsai_descendants_mem _ _ _).mp h)).symm
    · rintro rfl; exact self hA _
  exact ⟨y,mem_filter.mpr ⟨(bonsai_descendants_mem _ _ _).mpr hxy,by rw [one,card_singleton]⟩,hxy⟩

variable {R : Type} [CommRing R] {q : ℕ}
private abbrev depth (A : Fin n → Fin n → Prop) (x : Fin n) :=
  (D (fun y z => A z y) x).card - 1
private abbrev L (A : Fin n → Fin n → Prop) (x : Fin n) := leaves A (D A x)
private def chain (A : Fin n → Fin n → Prop) (x y : Fin n) :=
  (D A x).filter fun w => A w y ∧ (L A w).card = 1
private theorem leD {x y : Fin n} (h : y ∈ D A x) : A x y :=
  (bonsai_descendants_mem A x y).mp h
private theorem inD {x y : Fin n} (h : A x y) : y ∈ D A x :=
  (bonsai_descendants_mem A x y).mpr h
private theorem lsub (hA : is_bonsai_ancestor_order A)
    {x y : Fin n} (h : A x y) : L A y ⊆ L A x := by
  intro v hv
  obtain ⟨a,b⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨bonsai_descendants_nested hA h a,b⟩
private theorem lst {x w : Fin n} {y : ↥(L A x)} (h : w ∈ chain A x y) :
    L A w = {y.val} := by
  obtain ⟨_,p,c⟩ := mem_filter.mp h
  symm
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr
    ⟨inD p,(mem_filter.mp y.property).2⟩)) (by rw [c,card_singleton])
private theorem dsub (hA : is_bonsai_ancestor_order A)
    {x w : Fin n} {y : ↥(L A x)} (h : w ∈ chain A x y) :
    D A w ⊆ chain A x y := by
  intro u hu
  have p := lsub hA (leD hu)
  rw [lst (y:=y) h] at p
  obtain ⟨v,hv,_⟩ := leaf_below hA u
  have eq : v = y.val := mem_singleton.mp (p hv)
  have t : L A u = {y.val} := Subset.antisymm p
    (singleton_subset_iff.mpr (eq ▸ hv))
  exact mem_filter.mpr ⟨bonsai_descendants_nested hA (leD (mem_filter.mp h).1) hu,
    leD (mem_filter.mp (show y.val ∈ L A u by rw [t]; exact mem_singleton_self _)).1,
    by rw [t,card_singleton]⟩

private theorem indexes (hA : is_bonsai_ancestor_order A) (x : Fin n)
    (y : ↥(L A x)) :
    (chain A x y).image (fun w => (D A w).card-1) = range (chain A x y).card := by
  have im (w : Fin n) (h : w ∈ chain A x y) :
      (D A w).card - 1 ∈ range (chain A x y).card := by
    have c := card_le_card (dsub hA (y:=y) h)
    have b := card_pos.mpr (show (D A w).Nonempty from ⟨_,self hA _⟩)
    exact mem_range.mpr (by omega)
  have inj : Set.InjOn (fun w => (D A w).card-1) (chain A x y : Set (Fin n)) := by
    intro v hv w hw e
    have a := card_pos.mpr (show (D A v).Nonempty from ⟨_,self hA _⟩)
    have b := card_pos.mpr (show (D A w).Nonempty from ⟨_,self hA _⟩)
    change (D A v).card - 1 = (D A w).card - 1 at e
    apply bonsai_descendants_injective hA
    rcases hA.2.2.2.2 v w y (mem_filter.mp hv).2.1 (mem_filter.mp hw).2.1 with h|h
    · exact eq_of_subset_of_card_le (bonsai_descendants_nested hA h) (by
        change (D A v).card ≤ (D A w).card; omega) |>.symm
    · exact eq_of_subset_of_card_le (bonsai_descendants_nested hA h) (by
        change (D A w).card ≤ (D A v).card; omega)
  have eq : (chain A x y).image (fun w => (D A w).card-1) = range (chain A x y).card :=
    eq_of_subset_of_card_le (image_subset_iff.mpr im) (by rw [card_range,card_image_of_injOn inj])
  exact eq

private def tailCount {α : Type} (s : Finset α) (h : α → ℕ) (r : ℕ) :=
  (s.filter fun i => r ≤ h i).card
private def step (t : R) (k : ℕ) := ∑ i ∈ range k, t^i

private theorem truncated {α β : Type} (s : Finset α) (a : α → ℕ) (u : Finset β)
    (b : β → ℕ) {j : ℕ} (hj : 0 < j)
    (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ u, 0 < b i)
    (h : ∀ r : ℕ, 1 ≤ r → r ≤ j → tailCount s a r = tailCount u b r) (t : R) :
    (∏ i ∈ s, step t (min (a i) j)) = ∏ i ∈ u, step t (min (b i) j) := by
  have freq {γ : Type} (v : Finset γ) (f : γ → ℕ) (r : ℕ) (hr : r ≤ j) :
      (v.filter fun i => min (f i) j = r).card =
        tailCount v f r - (if r = j then 0 else tailCount v f (r+1)) := by
    by_cases hrj : r = j
    · subst r
      simp [tailCount]
    · have eq : v.filter (fun i => min (f i) j = r) =
          (v.filter fun i => r ≤ f i) \ (v.filter fun i => r+1 ≤ f i) := by
        ext i
        by_cases p : i ∈ v
        · simp only [mem_filter,mem_sdiff,p,true_and]
          omega
        · simp [p]
      have sub : v.filter (fun i => r+1 ≤ f i) ⊆ v.filter (fun i => r ≤ f i) :=
        fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,le_trans (Nat.le_succ _) (mem_filter.mp hi).2⟩
      rw [eq,card_sdiff_of_subset sub,if_neg hrj]
      rfl
  have left (i : α) (hi : i ∈ s) : min (a i) j ∈ Icc 1 j := by
    have := ha i hi; exact mem_Icc.mpr (by omega)
  have right (i : β) (hi : i ∈ u) : min (b i) j ∈ Icc 1 j := by
    have := hb i hi; exact mem_Icc.mpr (by omega)
  rw [← prod_fiberwise_of_maps_to' (g:=fun i => min (a i) j) left (step t),
    ← prod_fiberwise_of_maps_to' (g:=fun i => min (b i) j) right (step t)]
  refine prod_congr rfl ?_
  intro r hr
  obtain ⟨l,g⟩ := mem_Icc.mp hr
  rw [prod_const,prod_const,freq s a r g,freq u b r g,h r l g]
  by_cases z : r = j
  · simp [z]
  · rw [if_neg z,if_neg z,h (r+1) (by omega) (by omega)]

private theorem collapse (t : R) {j : ℕ} (ht : t^(j+1)=0) {k : ℕ} (hk : j < k) :
    t^k = 0 := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ k from hk)
  rw [hv,pow_add,ht,zero_mul]

private theorem absorb (t : R) {j : ℕ} (ht : t^(j+1)=0) (k : ℕ) (hk : 0 < k) :
    t^j * step t k = t^j := by
  unfold step
  rw [Finset.mul_sum,sum_eq_single_of_mem 0 (mem_range.mpr hk),pow_zero,mul_one]
  intro i _ he
  rw [← pow_add]
  exact collapse t ht (by omega)

private theorem perturb {α : Type} (s : Finset α) (a : α → ℕ)
    {j : ℕ} (hj : 0 < j) (t : R) (ht : t^(j+1)=0) (h : ∀ i ∈ s, 0 < a i) :
    (∏ i ∈ s, step t (a i)) =
      (∏ i ∈ s, step t (min (a i) j)) + (tailCount s a (j+1):R)*t^j := by
  have aux (v : Finset α) (hv : ∀ i ∈ v, 0 < a i) :
      t^j * (∏ i ∈ v, step t (a i)) = t^j := by
    induction v using Finset.induction_on with
    | empty => simp
    | @insert i v hi ih =>
      rw [prod_insert hi,← mul_assoc,absorb t ht _ (hv i (mem_insert_self _ _))]
      exact ih fun z hz => hv z (mem_insert_of_mem hz)
  induction s using Finset.induction_on with
  | empty => simp [tailCount]
  | @insert i s hi ih =>
    have pos := h i (mem_insert_self _ _)
    have sub : ∀ z ∈ s, 0 < a z := fun z hz => h z (mem_insert_of_mem hz)
    rw [prod_insert hi,prod_insert hi]
    by_cases g : j+1 ≤ a i
    · have add : step t (a i) = step t j + t^j := by
        unfold step
        rw [← sum_range_succ]
        exact (sum_subset (range_mono g) fun v _ hv =>
          collapse t ht (by simp only [mem_range] at hv; omega)).symm
      have sz : tailCount (insert i s) a (j+1) = tailCount s a (j+1)+1 := by
        unfold tailCount
        rw [filter_insert,if_pos g,card_insert_of_notMem (by simp [hi])]
      rw [add,min_eq_right (by omega),add_mul,aux s sub,ih sub,mul_add,
        show step t j * ((tailCount s a (j+1):R)*t^j) = (tailCount s a (j+1):R)*t^j by
          rw [mul_left_comm,mul_comm (step t j),absorb t ht _ hj],sz,Nat.cast_add,Nat.cast_one]
      ring
    · have sz : tailCount (insert i s) a (j+1) = tailCount s a (j+1) := by
        unfold tailCount
        rw [filter_insert,if_neg g]
      rw [min_eq_left (by omega),ih sub,mul_add,sz,mul_left_comm (step t (a i))
        (tailCount s a (j+1):R),mul_comm (step t (a i)) (t^j),absorb t ht _ pos]

private abbrev P := Polynomial ℤ
private theorem delta {α β : Type} (s : Finset α) (a : α → ℕ) (u : Finset β)
    (b : β → ℕ) {j : ℕ} (hj : 0 < j)
    (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ u, 0 < b i)
    (h : ∀ r : ℕ, 1 ≤ r → r ≤ j → tailCount s a r = tailCount u b r) :
    ((∏ i ∈ s, step (X:P) (a i)).coeff j:ℤ) - (∏ i ∈ u, step (X:P) (b i)).coeff j =
      (tailCount s a (j+1):ℤ) - (tailCount u b (j+1):ℤ) := by
  let I : Ideal P := Ideal.span {(X:P)^(j+1)}
  let f := Ideal.Quotient.mk I
  have ht : (f X)^(j+1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let c : ℤ := (tailCount s a (j+1):ℤ) - (tailCount u b (j+1):ℤ)
  have eq : f ((∏ i ∈ s, step (X:P) (a i)) - (∏ i ∈ u, step (X:P) (b i)) - C c * X^j) = 0 := by
    have g (k : ℕ) : f (step (X:P) k) = step (f X) k := by simp [step]
    have m : f (C c) = (c:P ⧸ I) := by
      rw [show (C c:P) = (c:P) by simpa only [Int.cast_id] using C_eq_intCast (R:=ℤ) c,map_intCast]
    simp only [map_sub,map_prod,g,map_mul,m,map_pow]
    rw [perturb s a hj _ ht ha,perturb u b hj _ ht hb,truncated s a u b hj ha hb h]
    unfold c
    push_cast
    ring
  have dv := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp eq)
  have z := X_pow_dvd_iff.mp dv j (Nat.lt_succ_self j)
  rw [coeff_sub,coeff_sub,coeff_C_mul_X_pow,if_pos rfl,sub_eq_zero] at z
  exact z

private def heads (A : Fin n → Fin n → Prop) (r : ℕ) :=
  univ.filter fun w => (D A w).card = r ∧ (L A w).card = 1
private abbrev spanLen (A : Fin n → Fin n → Prop) (x y : Fin n) := (chain A x y).card

private theorem root (A : Fin n → Fin n → Prop) {a : Fin n} (ha : ∀ y, A a y) :
    D A a = univ := by
  ext y
  exact iff_of_true (inD (ha y)) (mem_univ _)

private theorem count (hA : is_bonsai_ancestor_order A) {x : Fin n} (hx : ∀ y, A x y)
    {r : ℕ} (hr : 1 ≤ r) :
    (heads A r).card = tailCount (L A x) (spanLen A x) r := by
  choose f hf he using leaf_below hA
  have hfx (v : Fin n) : f v ∈ L A x := lsub hA (hx v) (hf v)
  have hv (v : Fin n) (h : v ∈ heads A r) : v ∈ chain A x (f v) :=
    mem_filter.mpr ⟨inD (hx v),he v,(mem_filter.mp h).2.2⟩
  unfold tailCount
  refine card_bij (fun v _ => f v) ?_ ?_ ?_
  · intro v h
    have p := card_le_card (dsub hA (y:=⟨f v,hfx v⟩) (hv v h))
    rw [(mem_filter.mp h).2.1] at p
    exact mem_filter.mpr ⟨hfx v,p⟩
  · intro v h w g ee
    have eq := (mem_filter.mp h).2.1.trans (mem_filter.mp g).2.1.symm
    have ne : ¬ Disjoint (D A v) (D A w) := not_disjoint_iff.mpr
      ⟨f v,inD (he v),by rw [ee]; exact inD (he w)⟩
    apply bonsai_descendants_injective hA
    rcases bonsai_descendants_comparable hA ne with t|t
    · exact eq_of_subset_of_card_le t eq.ge
    · exact (eq_of_subset_of_card_le t eq.le).symm
  · intro y hy
    obtain ⟨ly,hly⟩ := mem_filter.mp hy
    have hm : r-1 ∈ range (chain A x y).card :=
      mem_range.mpr (by change r ≤ (chain A x y).card at hly; omega)
    rw [← indexes hA x ⟨y,ly⟩] at hm
    obtain ⟨v,hv,hc⟩ := mem_image.mp hm
    have p := card_pos.mpr (show (D A v).Nonempty from ⟨_,self hA _⟩)
    have eq : L A v = {y} := lst (y:=⟨y,ly⟩) hv
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,by omega,by rw [eq,card_singleton]⟩,
      mem_singleton.mp (eq ▸ hf v : f v ∈ ({y}:Finset (Fin n)))⟩

private theorem positive (hA : is_bonsai_ancestor_order A) (x : Fin n) :
    ∀ y ∈ L A x, 0 < spanLen A x y := by
  intro y hy
  obtain ⟨hy,sy⟩ := mem_filter.mp hy
  have eq : D A y = {y} := (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (self hA y)) (by rw [sy,card_singleton])).symm
  have c : L A y = {y} := by unfold L leaves; rw [eq]; simp [sy]
  exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hA.1 _,by rw [c,card_singleton]⟩⟩

private theorem only_root (hA : is_bonsai_ancestor_order A)
    {a x : Fin n} (h : ∀ y, A a y) (c : (D A x).card = n) : x = a := by
  have eq : D A x = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [c,card_univ,Fintype.card_fin])
  exact hA.2.1 _ _ (leD (by rw [eq]; exact mem_univ _)) (h _)

private theorem reduce (hA : is_bonsai_ancestor_order A) {a : Fin n} (h : ∀ y, A a y)
    (g : ∀ x, n-2*q ≤ (D A x).card → (D A x).card = n) :
    bonsai_hook_excess_bound A (2*q) 0 ∧
    bonsai_signed_terminal_product A (2*q) 0 =
      ∏ y ∈ L A a, step (X:P) (spanLen A a y) := by
  have r := root A h
  have c : (D A a).card = n := by rw [r,card_univ,Fintype.card_fin]
  have da : depth A a = 0 := by
    have z : D (fun u v => A v u) a = {a} := by
      ext y
      rw [mem_singleton]
      exact ⟨fun t => hA.2.1 _ _ (leD (A:=fun u v => A v u) t) (h y),
        fun t => inD (A:=fun u v => A v u) (t ▸ h a)⟩
    rw [depth,z,card_singleton]
  have l : (L A a).card = bonsai_fringe_count A 1 := by unfold L; rw [r]; rfl
  have only (x : Fin n) (hx : n-2*q ≤ (D A x).card) := only_root hA h (g x hx)
  constructor
  · intro x hx
    rw [only x hx]
    change depth A a + (L A a).card ≤ bonsai_fringe_count A 1 + 0
    rw [da,l,zero_add,add_zero]
  · have sole : univ.filter (fun x => n-2*q ≤ (D A x).card ∧
        depth A x + (L A x).card = bonsai_fringe_count A 1+0) = {a} := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · exact fun z => only x z.1
      · rintro rfl; rw [da,l,c]; omega
    change (∑ x ∈ univ.filter (fun x => n-2*q ≤ (D A x).card ∧
        depth A x + (L A x).card = bonsai_fringe_count A 1+0),
        (-1:P)^(depth A x)*X^(n-(D A x).card-depth A x) * bonsai_terminal_product A x X) = _
    rw [sole,sum_singleton,da,c,Nat.sub_self,Nat.sub_zero,pow_zero,pow_zero,one_mul,one_mul]
    rfl

private theorem small {r q n c d : ℕ} (hr : 0 < r) (hq : r ≤ q) (hn : q*(q+1) < n)
    (hc : (r+1)*c < n) (hd : (r+1)*d < n)
    (hv : ((n-r:ℕ):ℤ) ∣ (n:ℤ)*((c:ℤ)-(d:ℤ))) : c = d := by
  have h := Nat.mul_le_mul hq (Nat.succ_le_succ hq)
  have l : r*(r+1) < n := lt_of_le_of_lt h hn
  have g : r < n := by nlinarith
  have sub := dvd_sub hv (dvd_mul_right ((n-r:ℕ):ℤ) ((c:ℤ)-(d:ℤ)))
  rw [← sub_mul,Nat.cast_sub g.le,sub_sub_cancel] at sub
  have lt (v : ℕ) (p : (r+1)*v < n) : r*v < n-r := by
    have pos := Nat.mul_lt_mul_of_pos_left p hr
    have hn' : n-r+r = n := Nat.sub_add_cancel g.le
    by_contra! ne
    have m := Nat.mul_le_mul_left (r+1) ne
    nlinarith
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs sub (by
    rw [Int.natAbs_mul,Int.natAbs_natCast,← Nat.cast_sub g.le,Int.natAbs_natCast]
    have ub : ((c:ℤ)-(d:ℤ)).natAbs ≤ max c d := by omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_left r ub)
      (by rw [mul_max_of_nonneg _ _ (Nat.zero_le _)]; exact max_lt (lt c hc) (lt d hd)))
  have e : (r:ℤ) ≠ 0 := by omega
  have := (mul_eq_zero.mp z).resolve_left e
  omega

private theorem result {n q : ℕ} (hq : 0 < q) (hn : q*(q+1) < n)
    (hnq : ∀ i : ℕ, 0 < i → i ≤ q → i ∣ n)
    {A B : Fin n → Fin n → Prop} (hA : is_bonsai_ancestor_order A)
    (hB : is_bonsai_ancestor_order B)
    (ga : ∀ x, n-2*q ≤ (bonsai_descendants A x).card → (bonsai_descendants A x).card = n)
    (gb : ∀ x, n-2*q ≤ (bonsai_descendants B x).card → (bonsai_descendants B x).card = n)
    (he : ∀ i : ℕ, i ≤ 2*q → bonsai_hook_moment A (n-i) = bonsai_hook_moment B (n-i)) :
    ∀ r : ℕ, 1 ≤ r → r ≤ q+1 →
    (Finset.univ.filter (fun x => (bonsai_descendants A x).card = r ∧
      ((bonsai_descendants A x).filter (fun y => (bonsai_descendants A y).card = 1)).card = 1)).card =
    (Finset.univ.filter (fun x => (bonsai_descendants B x).card = r ∧
      ((bonsai_descendants B x).filter (fun y => (bonsai_descendants B y).card = 1)).card = 1)).card := by
  obtain ⟨a,ha⟩ := hA.2.2.2.1
  obtain ⟨b,hb⟩ := hB.2.2.2.1
  have g : 2*q < n := by nlinarith
  have ga' : ∀ x, n-2*q ≤ (D A x).card → (D A x).card = n := ga
  have gb' : ∀ x, n-2*q ≤ (D B x).card → (D B x).card = n := gb
  obtain ⟨za,pa⟩ := reduce hA ha ga'
  obtain ⟨zb,pb⟩ := reduce hB hb gb'
  have ls : bonsai_fringe_count A 1 = bonsai_fringe_count B 1 := by
    let e := Equiv.swap a b
    have t : ∀ x, (D A x).card < 1 ∨ n-1 < (D A x).card ∨ (D B (e x)).card < 1 ∨
        n-1 < (D B (e x)).card → ∀ y, A x y ↔ B (e x) (e y) := by
      intro x hx y
      have a1 := card_pos.mpr (show (D A x).Nonempty from ⟨_,self hA _⟩)
      have b1 := card_pos.mpr (show (D B (e x)).Nonempty from ⟨_,self hB _⟩)
      have m : e a = b := Equiv.swap_apply_left _ _
      have eq : x = a := by
        rcases hx with u|u|u|u
        · omega
        · exact only_root hA ha (ga' x (by omega))
        · omega
        · exact e.injective ((only_root hB hb (gb' _ (by omega))).trans m.symm)
      rw [eq,m]
      exact iff_of_true (ha _) (hb _)
    exact (bonsai_hook_next_counts hA hB (k:=1) (m:=n-1)
      (by omega) (by omega) (by omega) e t (he 1 (by omega))).1
  have base (C : Fin n → Fin n → Prop) (z : is_bonsai_ancestor_order C) :
      (heads C 1).card = bonsai_fringe_count C 1 := by
    unfold heads bonsai_fringe_count
    apply congrArg Finset.card
    ext v
    simp only [mem_filter,mem_univ,true_and]
    refine ⟨fun p => p.1,?_⟩
    intro hv
    have hh : D C v = {v} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (self z _)) (by rw [card_singleton,hv])).symm
    have le : L C v = {v} := by
      apply Subset.antisymm
      · exact fun x h => hh ▸ (show x ∈ D C v from (mem_filter.mp h).1)
      · exact singleton_subset_iff.mpr (mem_filter.mpr ⟨self z _,hv⟩)
    exact ⟨hv,by rw [le,card_singleton]⟩
  have bound (r : ℕ) (hr : r < n) (C : Fin n → Fin n → Prop)
      (z : is_bonsai_ancestor_order C) : r * (heads C r).card < n := by
    have sub : (heads C r).card ≤ bonsai_fringe_count C r :=
      card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1⟩)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left r sub) (bonsai_fringe_packing z hr)
  change ∀ r, 1 ≤ r → r ≤ q+1 → (heads A r).card = (heads B r).card
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr hs
    obtain _|j := r
    · omega
    by_cases zero : j = 0
    · subst j; rw [base A hA,base B hB,ls]
    have hh : ∀ i, 1 ≤ i → i ≤ j → tailCount (L A a) (spanLen A a) i =
        tailCount (L B b) (spanLen B b) i := by
      intro i hi hi'
      rw [← count hA ha hi,← count hB hb hi]
      exact ih i (by omega) hi (by omega)
    have hv := bonsai_hooks_terminal_residue (M:=n) (j:=j) hA hB g (by omega) za zb ls
      (fun i h => he i (by omega)) (fun i hi h => hnq i hi (by omega))
    rw [pa,pb,delta _ _ _ _ (by omega) (positive hA a) (positive hB b) hh,
      ← count hA ha (show 1 ≤ j+1 by omega),← count hB hb (show 1 ≤ j+1 by omega)] at hv
    exact small (r:=j) (by omega) (by omega) hn (bound _ (by omega) A hA) (bound _ (by omega) B hB) hv

end
end BonsaiTerminalProfile

theorem bonsai_hooks_terminal_profile {n q : ℕ} (hq : 0 < q) (hn : q*(q+1) < n)
    (hnq : ∀ i : ℕ, 0 < i → i ≤ q → i ∣ n)
    {A B : Fin n → Fin n → Prop} (hA : is_bonsai_ancestor_order A)
    (hB : is_bonsai_ancestor_order B)
    (ga : ∀ x, n-2*q ≤ (bonsai_descendants A x).card → (bonsai_descendants A x).card = n)
    (gb : ∀ x, n-2*q ≤ (bonsai_descendants B x).card → (bonsai_descendants B x).card = n)
    (he : ∀ i : ℕ, i ≤ 2*q → bonsai_hook_moment A (n-i) = bonsai_hook_moment B (n-i)) :
    ∀ r : ℕ, 1 ≤ r → r ≤ q+1 →
    (Finset.univ.filter (fun x => (bonsai_descendants A x).card = r ∧
      ((bonsai_descendants A x).filter (fun y => (bonsai_descendants A y).card = 1)).card = 1)).card =
    (Finset.univ.filter (fun x => (bonsai_descendants B x).card = r ∧
      ((bonsai_descendants B x).filter (fun y => (bonsai_descendants B y).card = 1)).card = 1)).card := by
  exact BonsaiTerminalProfile.result hq hn hnq hA hB ga gb he
