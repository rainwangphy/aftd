import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiFiniteSpineWeights
import AFTD.Kb.Tcs.BonsaiTerminalRankOneIdeals
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiLevelStopMatch
import AFTD.Kb.Tcs.BonsaiLevelCrossRead
import AFTD.Kb.Tcs.BonsaiLevelSeparationTransfer
import AFTD.Kb.Tcs.BonsaiHookQuietIntervals
import AFTD.Kb.Tcs.BonsaiLeafDepthWindow
import AFTD.Kb.Tcs.BonsaiSingleStretchRecognition
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.BonsaiLeafChainWindow
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# bonsai_separated_depth_recognition

Topic: combinatorics   Node: 70904429af37

Provenance: original. Related work: OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2536. One-sided recognition from high hooks with arbitrarily spaced unary paths under a separation condition on nonunary depths. Uses bonsai_leaf_depth_window and bonsai_hook_quiet_intervals. Experiment 81348 tests the limitation of level counts.

For every natural L there is a natural H such that the following holds for every natural m. Let A,B be rooted ancestor orders on Fin n and let A have at most L leaves. Define depth as the number of ancestors counting the vertex itself. Call a vertex special if its number of children is different from one, where children are descendants one level deeper. In A suppose that all special vertices have depths greater than m+H and that the depths of any two distinct special vertices differ by more than m+H. If the hook moments of A and B agree for all orders k with m≤k, 2≤k and k≤n, then there is a permutation e of Fin n such that A x y holds exactly when B (e x) (e y) holds for all x,y.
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

def fits (A B : Fin n → Fin n → Prop) (S T : Finset (Fin n)) (k : ℕ) :=
  same k (∏ x ∈ S, I A x) (∏ x ∈ T, I B x) ∧
  same k (∑ x ∈ S, (I A x-1)) (∑ x ∈ T, (I B x-1))

lemma fits.symm (h : fits A B S T k) : fits B A T S k := ⟨h.1.symm,h.2.symm⟩

lemma fits.insert {a b : Fin n} (h : fits A B S T k) (eq : I A a = I B b)
    (ha : a ∉ S) (hb : b ∉ T) : fits A B (insert a S) (insert b T) k := by
  unfold fits
  rw [prod_insert ha,prod_insert hb,sum_insert ha,sum_insert hb,eq]
  exact ⟨(same.refl _ _).mul h.1,(same.refl _ _).add h.2⟩

lemma fits.fulls (e : S.card = T.card)
    (hu : ∀ x ∈ S, full k (I A x)) (hv : ∀ x ∈ T, full k (I B x)) :
    fits A B S T k := by
  have w := full.prod hu
  rw [e] at w
  refine ⟨w.trans (full.prod hv).symm,?_⟩
  intro i l
  rw [finsetSum_coeff,finsetSum_coeff]
  have u : (∑ x ∈ S, (I A x - 1).coeff i) = ∑ _x ∈ S, (geom k - 1).coeff i :=
    sum_congr rfl fun x ex => ((hu x ex).same.sub (same.refl _ _)) i l
  have v : (∑ x ∈ T, (I B x - 1).coeff i) = ∑ _x ∈ T, (geom k - 1).coeff i :=
    sum_congr rfl fun x ex => ((hv x ex).same.sub (same.refl _ _)) i l
  rw [u,v,sum_const,sum_const,e]

def paired (A B : Fin n → Fin n → Prop) (u v : Fin n → ℕ) (S T : Finset (Fin n)) :=
    (∏ x ∈ S, I A x) = (∏ y ∈ T, I B y) ∧ S.image u = T.image v

def mismatch (A B : Fin n → Fin n → Prop) (u v : Fin n → ℕ) (S T : Finset (Fin n))
    (d g : ℕ) :=
    ∃ x ∈ S, ∃ y ∈ T, u x + g < v y ∧ fits A B (S.erase x) (T.erase y) (u x-d+g)

lemma mismatch.insert {a b : Fin n} {u v : Fin n → ℕ}
    (h : mismatch A B u v (S.erase a) (T.erase b) d g)
    (ha : a ∈ S) (hb : b ∈ T) (eq : I A a = I B b) : mismatch A B u v S T d g := by
  obtain ⟨x,hx,y,hy,lt,f⟩ := h
  obtain ⟨ne,e⟩ := mem_erase.mp hx
  obtain ⟨ne',e'⟩ := mem_erase.mp hy
  rw [erase_right_comm,erase_right_comm (s:=T)] at f
  have u := f.insert eq (notMem_erase _ _) (notMem_erase _ _)
  rw [insert_erase (mem_erase.mpr ⟨ne.symm,ha⟩),insert_erase (mem_erase.mpr ⟨ne'.symm,hb⟩)] at u
  exact ⟨x,e,y,e',lt,u⟩


variable {u v : Fin n → ℕ}

def stems (A : Fin n → Fin n → Prop) (u : Fin n → ℕ) (S : Finset (Fin n)) (d g : ℕ) :=
    (∀ x ∈ S, ∀ k, d+k ≤ u x → full k (I A x)) ∧
    (∀ x ∈ S, d < u x) ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → u x+g < u y ∨ u y+g < u x

lemma stems.sub (f : stems A u S d g) (e : T ⊆ S) : stems A u T d g :=
  ⟨fun x hx => f.1 x (e hx),fun x hx => f.2.1 x (e hx),
    fun x hx y hy => f.2.2 x (e hx) y (e hy)⟩

lemma mismatch.early {x y : Fin n}
    (e : S.card = T.card) (f : stems A u S d g) (h : stems B v T d g)
    (hx : x ∈ S) (hy : y ∈ T) (lt : u x+g < v y)
    (mx : ∀ a ∈ S, u x ≤ u a) (my : ∀ b ∈ T, v y ≤ v b) :
    mismatch A B u v S T d g := by
  have de := f.2.1 x hx
  refine ⟨x,hx,y,hy,lt,fits.fulls ?_ ?_ ?_⟩
  · rw [card_erase_of_mem hx,card_erase_of_mem hy,e]
  · intro a ea
    obtain ⟨ne,t⟩ := mem_erase.mp ea
    have l := mx a t
    have r := f.2.2 x hx a t ne.symm
    exact f.1 a t _ (by omega)
  intro b eb
  have t := (mem_erase.mp eb).2
  have l := my b t
  exact h.1 b t _ (by omega)

lemma pair_or (e : S.card = T.card) (f : stems A u S d g) (h : stems B v T d g)
    (links : ∀ x ∈ S, ∀ y ∈ T, u x+g < v y ∨ v y+g < u x ∨
      (u x = v y ∧ I A x = I B y)) :
    paired A B u v S T ∨ mismatch A B u v S T d g ∨ mismatch B A v u T S d g := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with z|z
    · subst S
      have t : T = ∅ := card_eq_zero.mp e.symm
      left
      simp [paired,t]
    have tt : T.Nonempty := card_pos.mp (e ▸ card_pos.mpr z)
    obtain ⟨x,hx,mx⟩ := exists_min_image S u z
    obtain ⟨y,hy,my⟩ := exists_min_image T v tt
    rcases links x hx y hy with lt|lt|⟨q,w⟩
    · exact .inr (.inl (.early e f h hx hy lt mx my))
    · exact .inr (.inr (.early e.symm h f hy hx lt my mx))
    have l : (S.erase x).card = (T.erase y).card := by
      rw [card_erase_of_mem hx,card_erase_of_mem hy,e]
    have rec' := ih _ (erase_ssubset hx) l (f.sub (erase_subset _ _)) (h.sub (erase_subset _ _))
      (fun a ea b eb => links a (mem_erase.mp ea).2 b (mem_erase.mp eb).2)
    rcases rec' with ⟨z₁,z₂⟩|z₁|z₂
    · left
      unfold paired
      constructor
      · rw [←mul_prod_erase S _ hx,←mul_prod_erase T _ hy,w,z₁]
      · rw [←insert_erase hx,←insert_erase hy,image_insert,image_insert,z₂,q]
    · exact .inr (.inl (z₁.insert hx hy w))
    · exact .inr (.inr (z₂.insert hy hx w.symm))


lemma I_nn (A : Fin n → Fin n → Prop) (x : Fin n) : nn (I A x) := by
  intro i
  rw [I,BonsaiIdeals.ideals,finsetSum_coeff]
  refine sum_nonneg fun _ _ => ?_
  rw [coeff_X_pow]
  split <;> norm_num

lemma I_zero (ha : is_bonsai_ancestor_order A) (x : Fin n) : (I A x).coeff 0 = 1 := by
  rw [I_eq ha]
  simp

lemma prod_data (ha : is_bonsai_ancestor_order A) (S : Finset (Fin n)) :
    nn (∏ x ∈ S, I A x) ∧ (∏ x ∈ S, I A x).coeff 0 = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [nn.one]
  | @insert x s e ih =>
    rw [prod_insert e,mul_coeff_zero,I_zero ha,ih.2,one_mul]
    exact ⟨(I_nn A x).mul ih.1,rfl⟩

lemma prod_rest (ha : is_bonsai_ancestor_order A) (e : S.Nonempty) :
    nn ((∏ x ∈ S, I A x)-1) ∧ 0 < ((∏ x ∈ S, I A x)-1).coeff 1 := by
  have s := prod_data ha S
  refine ⟨s.1.rest s.2,?_⟩
  obtain ⟨x,hx⟩ := e
  have p := prod_data ha (S.erase x)
  have a := factor_le (I_nn A x) p.1 1 0
  have b : (I A x).coeff 1 = 1 := by
    rw [I_eq ha x,coeff_add,coeff_one,if_neg (by decide : (1:ℕ) ≠ 0),
      show (1:ℕ)=0+1 by rfl,coeff_X_mul,(prod_data ha _).2,zero_add]
  rw [p.2,b,one_mul] at a
  rw [←mul_prod_erase S _ hx,coeff_sub,coeff_one,if_neg (by decide : (1:ℕ) ≠ 0),sub_zero]
  exact lt_of_lt_of_le (by decide : (0:ℤ) < 1) a

lemma signed_mul (h : ∀ j ≤ r, p.coeff j = 0) (sg : ∀ j, r < j → j ≤ k → 0 < p.coeff j)
    (qn : nn q) (q1 : 0 < q.coeff 1) (il : r+2 ≤ i) (iu : i ≤ k) :
    0 < (p*q).coeff i := by
  rw [coeff_mul]
  refine sum_pos' ?_ ⟨(i-1,1),mem_antidiagonal.mpr (by dsimp; omega),
    mul_pos (sg (i-1) (by omega) (by omega)) q1⟩
  intro z ez
  have : z.1+z.2=i := mem_antidiagonal.mp ez
  refine mul_nonneg ?_ (qn z.2)
  by_cases e : z.1 ≤ r
  · exact (h z.1 e).symm.le
  exact (sg _ (by omega) (by omega)).le

lemma distinct_mul {u : Polynomial ℤ} (hp : full r p) (hq : full k q)
    (sg : (∀ j, r < j → j ≤ k → p.coeff j = 0) ∨
      (∀ j, r < j → j ≤ k → 1 < p.coeff j))
    (un : nn u) (u1 : 0 < u.coeff 1) (il : r+2 ≤ i) (iu : i ≤ k) :
    ((p-q)*u).coeff i ≠ 0 := by
  have e : ∀ j ≤ r, (p-q).coeff j = 0 := by
    intro j l
    rw [coeff_sub,hp j l,hq j (by omega),sub_self]
  rcases sg with a|a
  · have t := signed_mul (p:=-(p-q)) (r:=r) (k:=k) (fun j l => by rw [coeff_neg,e _ l,neg_zero])
      (fun j l v => by rw [coeff_neg,coeff_sub,hq j v,a j l v]; norm_num) un u1 il iu
    rw [neg_mul,coeff_neg] at t
    omega
  exact (signed_mul e (fun j l v => by rw [coeff_sub,hq j v]; exact sub_pos.mpr (a j l v))
    un u1 il iu).ne'


lemma pair_read (ha : is_bonsai_ancestor_order A) (hy : y ∈ kids A x) (i : ℕ) :
    (R A x).coeff (i+1) =
      (I A y * (∏ a ∈ (kids A x).erase y, I A a) - 1 -
      ((I A y - 1) + ∑ a ∈ (kids A x).erase y, (I A a - 1))).coeff i := by
  rw [R,I_eq ha x,add_sub_cancel_left,←mul_prod_erase _ (I A) hy,
    ←add_sum_erase _ (fun u => I A u-1) hy]
  rw [show (X:Polynomial ℤ)*(I A y * ∏ a ∈ (kids A x).erase y, I A a) - X =
    X*(I A y * (∏ a ∈ (kids A x).erase y, I A a)-1) by ring,
    ←mul_sub,coeff_X_mul]

lemma detect (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    {x' : Fin n} (hx : 2 ≤ degree A x)
    (hy : y ∈ kids A x) (hz : z ∈ kids B x')
    (h : fits A B ((kids A x).erase y) ((kids B x').erase z) k)
    (hp : full r (I A y)) (hq : full k (I B z))
    (sg : (∀ j, r < j → j ≤ k → (I A y).coeff j = 0) ∨
      (∀ j, r < j → j ≤ k → 1 < (I A y).coeff j))
    (il : r+2 ≤ i) (iu : i ≤ k) :
    (R A x).coeff (i+1) ≠ (R B x').coeff (i+1) := by
  have ne : ((kids A x).erase y).Nonempty := by
    rw [←card_pos,card_erase_of_mem hy]
    unfold degree at hx
    omega
  obtain ⟨a,b⟩ := prod_rest ha ne
  have test := distinct_mul hp hq sg a b il iu
  rw [pair_read ha hy,pair_read hb hz]
  have sameB := (((same.refl k (I B z)).mul h.1).sub (same.refl k 1)).sub
    ((same.refl k (I B z - 1)).add h.2)
  rw [←sameB _ iu]
  intro bad
  apply test
  rw [show (I A y - I B z) * ((∏ a ∈ (kids A x).erase y, I A a) - 1) =
      (I A y * (∏ a ∈ (kids A x).erase y, I A a) - 1 -
        ((I A y - 1) + ∑ a ∈ (kids A x).erase y, (I A a - 1))) -
      (I B z * (∏ a ∈ (kids A x).erase y, I A a) - 1 -
        ((I B z - 1) + ∑ a ∈ (kids A x).erase y, (I A a - 1))) by ring,
    coeff_sub,bad,sub_self]

end
end BonsaiFar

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

lemma child_depth (ha : is_bonsai_ancestor_order A) (e : y ∈ kids A x) :
    dep A x < ht ha y := by
  have := (mem_kids.mp e).1
  exact lt_of_lt_of_le (by omega : dep A x < dep A y) (dep_mono ha (head_spec ha y).2.1)

lemma children (ha : is_bonsai_ancestor_order A) (fa : far A g) (x : Fin n) :
    stems A (ht ha) (kids A x) (dep A x) g := by
  refine ⟨fun y ey k => stem_full ha (mem_kids.mp ey).1,fun _ e => child_depth ha e,?_⟩
  intro a ea b eb ne
  apply fa.2 _ _ (head_spec ha a).1 (head_spec ha b).1
  intro eq
  have h := (head_spec ha a).2.1
  rw [eq] at h
  exact ne (ancestor_eq ha h (head_spec ha b).2.1
    ((mem_kids.mp ea).1.trans (mem_kids.mp eb).1.symm))

lemma one_R (ha : is_bonsai_ancestor_order A) (fa : far A g) (e : stop A x) :
    total A (dep A x) = R A x := by
  rw [total,sum_eq_single_of_mem x (mem_level.mpr rfl)]
  intro y ey ne
  have q : degree A y = 1 := by
    by_contra n
    exact ne (stop_eq fa n e (mem_level.mp ey))
  obtain ⟨a,t⟩ := card_eq_one.mp q
  rw [R,I_eq ha,t,prod_singleton,sum_singleton]
  ring

lemma impossible (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (fa : far A g) (sx : stop A x) (xy : dep A x = dep B y)
    (dense : ∀ r : ℕ, ∃ i : ℕ, r+3 ≤ i ∧ i ≤ r+g+1 ∧
        (R A x).coeff i = (R B y).coeff i)
    (bad : mismatch A B (ht ha) (ht hb) (kids A x) (kids B y) (dep A x) g) :
    False := by
  obtain ⟨a,ea,b,eb,lt,h⟩ := bad
  have z : 0 < degree A x := card_pos.mpr ⟨_,ea⟩
  have two : 2 ≤ degree A x := by unfold stop at sx; omega
  let r := ht ha a - dep A x
  have l := child_depth ha ea
  have t : ht ha a = dep A x+r := by unfold r; omega
  have p := stem_full ha (mem_kids.mp ea).1 (k:=r) (by omega)
  have q := stem_full hb (mem_kids.mp eb).1 (k:=r+g) (by omega)
  have sg := stem_sign ha fa (mem_kids.mp ea).1 t
  obtain ⟨i,u,v,e⟩ := dense r
  rw [show i=i-1+1 by omega] at e
  exact detect ha hb two ea eb h p q sg (i:=i-1) (by omega) (by omega) e

def belowPair (A B : Fin n → Fin n → Prop) (x y : Fin n) :=
  ∀ a b, stop A a → stop B b → dep A a = dep B b → A x a → B y b

lemma pass (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (fb : far B g) (sy : stop B y) (xy : dep A x = dep B y)
    (eq : (kids A x).image (ht ha) = (kids B y).image (ht hb))
    (deeper : ∀ a b, a ∈ kids A x → b ∈ kids B y → ht ha a = ht hb b →
      belowPair A B (head ha a) (head hb b)) : belowPair A B x y := by
  intro a b sa sb e xa
  by_cases ax : a = x
  · subst a
    rw [stop_eq fb sy sb (xy.symm.trans e)]
    exact hb.1 _
  have t : a ∈ (lower A x).erase x := mem_erase.mpr ⟨ax,lo.mpr xa⟩
  rw [lower_kids ha] at t
  obtain ⟨u,eu,ua⟩ := mem_biUnion.mp t
  have m : ht ha u ∈ (kids A x).image (ht ha) := mem_image.mpr ⟨u,eu,rfl⟩
  rw [eq] at m
  obtain ⟨v,ev,vu⟩ := mem_image.mp m
  have k := deeper u v eu ev vu.symm a b sa sb e ((head_spec ha u).2.2 a sa (lo.mp ua))
  exact hb.2.2.1 _ _ _ (mem_kids.mp ev).2 (hb.2.2.1 _ _ _ (head_spec hb v).2.1 k)


def frequent (A B : Fin n → Fin n → Prop) (g : ℕ) :=
  ∀ r : ℕ, ∃ i : ℕ, r+3 ≤ i ∧ i ≤ r+g+1 ∧
    ∀ x, stop A x → (total A (dep A x)).coeff i = (total B (dep A x)).coeff i

lemma matched (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (fa : far A g) (fb : far B g)
    (levels : ∀ d, (level A d).card = (level B d).card)
    (back : ∀ y, stop B y → ∃ x, dep A x = dep B y ∧ stop A x)
    (dense : frequent A B g) (m : ℕ) :
    ∀ x y, stop A x → stop B y → dep A x = dep B y → n < dep A x+m →
    I A x = I B y ∧ belowPair A B x y ∧ belowPair B A y x := by
  induction m with
  | zero =>
    intro x y sx sy e d
    have := dep_le A x
    omega
  | succ m ih =>
    intro x y sx sy xy big
    have deeper (a b : Fin n) (ea : a ∈ kids A x) (e : ht ha a = ht hb b) :=
      ih (head ha a) (head hb b) (head_spec ha a).1 (head_spec hb b).1 e
        (by have w := child_depth ha ea; unfold ht at w; omega)
    have py := children hb fb y
    rw [←xy] at py
    have l : (kids A x).card = (kids B y).card := degree_eq ha hb fa fb levels sx sy xy
    have h := pair_or l (children ha fa x) py
    have status : paired A B (ht ha) (ht hb) (kids A x) (kids B y) ∨
        mismatch A B (ht ha) (ht hb) (kids A x) (kids B y) (dep A x) g ∨
        mismatch B A (ht hb) (ht ha) (kids B y) (kids A x) (dep A x) g := by
      apply h
      intro a ea b eb
      by_cases t : ht ha a = ht hb b
      · refine .inr (.inr ⟨t,stem_equal ha hb ?_ t (deeper a b ea t).1⟩)
        rw [(mem_kids.mp ea).1,(mem_kids.mp eb).1,xy]
      obtain ⟨c,cd,sc⟩ := back _ (head_spec hb b).1
      change dep A c = ht hb b at cd
      have ne : head ha a ≠ c := fun u => t ((congrArg (dep A) u).trans cd)
      have bnd := fa.2 _ _ (head_spec ha a).1 sc ne
      rw [cd] at bnd
      exact bnd.imp_right Or.inl
    have rc (r : ℕ) : ∃ i : ℕ, r+3 ≤ i ∧ i ≤ r+g+1 ∧
        (R A x).coeff i = (R B y).coeff i := by
      obtain ⟨i,a,b,t⟩ := dense r
      have u := t x sx
      rw [one_R ha fa sx,xy,one_R hb fb sy] at u
      exact ⟨i,a,b,u⟩
    rcases status with good|bad|bad
    · refine ⟨by rw [I_eq ha,I_eq hb,good.1],pass ha hb fb sy xy good.2 ?_,
        pass hb ha fa sx xy.symm good.2.symm ?_⟩
      · exact fun a b ea _ e => (deeper a b ea e).2.1
      exact fun b a _ ea e => (deeper a b ea e.symm).2.2
    · exact (impossible ha hb fa sx xy rc bad).elim
    rw [xy] at bad
    refine (impossible hb ha fb sy xy.symm ?_ bad).elim
    intro r
    obtain ⟨i,a,b,t⟩ := rc r
    exact ⟨i,a,b,t.symm⟩


lemma recover_far (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (fa : far A g) (fb : far B g)
    (leaf : (BonsaiLeaf.tips A univ).card = (BonsaiLeaf.tips B univ).card)
    (levels : ∀ d, (level A d).card = (level B d).card)
    (dense : frequent A B g) : ∃ e : Equiv.Perm (Fin n), ∀ x y, A x y ↔ B (e x) (e y) := by
  obtain ⟨_,forth,back⟩ := level_match ha hb fa leaf (fun d _ => levels d)
  let f : {x // stop A x} → {y // stop B y} := fun x =>
    ⟨(forth x x.property).choose,(forth x x.property).choose_spec.2⟩
  have h (x : {x // stop A x}) : dep A x.val = dep B (f x).val :=
    (forth x x.property).choose_spec.1.symm
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    apply stop_eq fa x.property y.property
    rw [h x,h y,e]
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x,u,v⟩ := back _ y.property
    refine ⟨⟨x,v⟩,Subtype.ext (stop_eq fb (f ⟨x,v⟩).property y.property ?_)⟩
    exact (h ⟨x,v⟩).symm.trans u
  apply stop_iso ha hb (Equiv.ofBijective f ⟨inj,sur⟩) h
  intro x y
  have t := matched ha hb fa fb levels back dense (n+1) _ _ x.property (f x).property (h x) (by omega)
  exact ⟨t.2.1 _ _ y.property (f y).property (h y),t.2.2 _ _ (f y).property y.property (h y).symm⟩

end
end BonsaiFar

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiFar
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {n d L g i : ℕ} {A B : Fin n → Fin n → Prop}

lemma finish_tips (A : Fin n → Fin n → Prop) :
    {x | ∀ y, A x y → x=y}.ncard = (BonsaiLeaf.tips A univ).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext
  simp [BonsaiLeaf.tips]

lemma finish_level (A : Fin n → Fin n → Prop) (d : ℕ) :
    {z : Fin n | {u : Fin n | A u z}.ncard = d}.ncard = (level A d).card := by
  have e (z : Fin n) : {u : Fin n | A u z}.ncard = dep A z := by
    unfold dep
    rw [← Set.ncard_coe_finset]
    congr 1
    ext
    simp
  rw [← Set.ncard_coe_finset]
  congr 1
  ext
  simp [e]

lemma finish_outside (A : Fin n → Fin n → Prop) (h : n < d) : level A d = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  exact h.not_ge ((mem_level.mp hx) ▸ dep_le A x)

/-- Transfer each blank row simultaneously to all the separated depths. -/
lemma finish_blank (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (fa : far A g) (hl : (BonsaiLeaf.tips A univ).card ≤ L)
    (hr : (BonsaiLeaf.tips B univ).card ≤ L) (lg : L ≤ g)
    (back : ∀ y, stop B y → ∃ x, dep A x = dep B y ∧ stop A x)
    (hi : 3 ≤ i) (blankrow : ∀ j, ((BonsaiWindow.formDiff A B).coeff i).coeff j = 0) :
    ∀ x, stop A x → (total A (dep A x)).coeff i = (total B (dep A x)).coeff i := by
  intro x hx
  have gd := fa.1 x hx
  have a (y : Fin n) (lo : dep A y < dep A x) (hi : dep A x ≤ dep A y + L) :
      ¬stop A y := by
    intro hy
    have ne : y ≠ x := fun e => lo.ne (congrArg (dep A) e)
    have := fa.2 y x hy hx ne
    omega
  have b (y : Fin n) (lo : dep B y < dep A x) (hi : dep A x ≤ dep B y + L) :
      ¬stop B y := by
    intro hy
    obtain ⟨z, e, hz⟩ := back y hy
    exact a z (by omega) (by omega) hz
  exact read_cross ha hb hl hr (by omega) hi a b blankrow

end
end BonsaiFar

open BonsaiFar in
theorem bonsai_separated_depth_recognition :
    ∀ L : ℕ, ∃ H : ℕ, ∀ m : ℕ, ∀ {n : ℕ} {A B : Fin n → Fin n → Prop},
    is_bonsai_ancestor_order A → is_bonsai_ancestor_order B →
    {x | ∀ y, A x y → x=y}.ncard ≤ L →
    (let d := fun x => {v | A v x}.ncard
     let special := fun x => {y | A x y ∧ d y = d x + 1}.ncard ≠ 1
     (∀ x, special x → m+H < d x) ∧
      ∀ x y, special x → special y → x ≠ y → d x + (m+H) < d y ∨ d y + (m+H) < d x) →
    (∀ k, m ≤ k → 2 ≤ k → k ≤ n → bonsai_hook_moment A k = bonsai_hook_moment B k) →
    ∃ e : Equiv.Perm (Fin n), ∀ x y, A x y ↔ B (e x) (e y) := by
  classical
  intro L
  obtain ⟨C, depth⟩ := bonsai_leaf_depth_window L
  obtain ⟨D, _, quiet⟩ := bonsai_hook_quiet_intervals L 1 (by decide)
  let H := L+C+D+6
  refine ⟨H,?_⟩
  intro m
  let g := m+H
  let l := m+2
  have size : g=m+(L+C+D+6) := rfl
  have lg : L ≤ g := by omega
  have cg : l+C ≤ g := by unfold l; omega
  have dg : l+D+4 ≤ g := by unfold l; omega
  intro n A B ha hb bound orig hook
  have fa : far A g := by
    have h (x : Fin n) : {v | A v x}.ncard = dep A x := by
      unfold dep BonsaiCrown.upper
      rw [←Set.ncard_coe_finset]
      congr 1
      ext
      simp
    have e (x : Fin n) :
        {y | A x y ∧ dep A y = dep A x+1}.ncard = degree A x := by
      unfold degree
      rw [←Set.ncard_coe_finset]
      congr 1
      ext
      simp [and_comm]
    simp only [h,e] at orig
    exact orig
  have big : g < n := by
    obtain ⟨r, _⟩ := ha.2.2.2.1
    obtain ⟨x, hx, _⟩ := first_stop ha r
    exact (fa.1 x hx.1).trans_le (dep_le A x)
  have leaf : (BonsaiLeaf.tips A Finset.univ).card = (BonsaiLeaf.tips B Finset.univ).card := by
    rw [← finish_tips, ← finish_tips]
    exact BonsaiRecognize.leafEq ha hb (by omega) (hook (n-1) (by omega) (by omega) (by omega))
  have hl := (finish_tips A).symm.le.trans bound
  have hr := leaf.symm.le.trans hl
  have eq : ∀ k, l ≤ k → 1 ≤ k → k ≤ n → bonsai_hook_moment A k = bonsai_hook_moment B k :=
    fun k hk _ hn => hook k (by unfold l at hk; omega) (by unfold l at hk; omega) hn
  have high (d : ℕ) (hd : g ≤ d) : (level A d).card = (level B d).card := by
    by_cases small : d ≤ n
    · rw [← finish_level, ← finish_level]
      exact depth ha hb bound l eq d (cg.trans hd) small
    · have out : n < d := by omega
      rw [finish_outside A out, finish_outside B out]
  obtain ⟨levels, _, back⟩ := level_match ha hb fa leaf high
  have dense : ∀ r : ℕ, ∃ i : ℕ, r+3 ≤ i ∧ i ≤ r+g+1 ∧
      ∀ x, stop A x → (total A (dep A x)).coeff i = (total B (dep A x)).coeff i := by
    intro r
    by_cases inside : r+g+1 ≤ n+1
    · obtain ⟨i, lo, up, near, zero⟩ :=
        (quiet (m := l) ha hb hl hr eq (r+g+1) (by omega) inside).2
      refine ⟨i, by omega, by omega, ?_⟩
      exact finish_blank ha hb fa hl hr lg back (by omega : 3 ≤ i)
        (zero i le_rfl (by omega))
    · refine ⟨r+g+1, by omega, le_rfl, ?_⟩
      exact finish_blank ha hb fa hl hr lg back (by omega : 3 ≤ r+g+1)
        (fun j => BonsaiDeep.hookOutside ha hb (.inr (by omega)))
  have sameR : ∃ i, 2 ≤ i ∧ i ≤ g ∧
      ∀ x, stop A x → (total A (dep A x)).coeff (i+1) = (total B (dep A x)).coeff (i+1) := by
    obtain ⟨i, lo, hi, same⟩ := dense 0
    refine ⟨i-1, by omega, by omega, ?_⟩
    rw [show i-1+1 = i by omega]
    exact same
  have fb := other_far ha hb fa leaf high (by omega) sameR
  exact recover_far ha hb fa fb leaf levels dense
