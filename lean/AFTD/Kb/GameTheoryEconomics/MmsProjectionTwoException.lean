import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThreeDistinctFailureBound
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualFull
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.Tcs.V

/-!
# mms_projection_two_exception

Topic: fair_division   Node: 03080c6ae948

Provenance: helper lemma. OP-4106, session 6 of subadditive_half_mms, state/campaigns/subadditive_half_mms/session6.md. Reuses the switched packing in mms_three_distinct_failure_bound. Experiments 76402, 76408, 76412, 76421 and 76438–76441.

Three equally large families X,Y,Z of at least three monotone self-dual rules each have disjoint minimal supports within each family. For x in X outside Z and z in Z outside X, count how many y in Y other than x block a simultaneous disjoint win with x and z. Sum the positive parts of those counts minus one, then add the number of rules shared by X and Y outside Z. If this exceeds |X∖Z| times (|Z|−1), exactly two rules of X are absent from Z.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace MmsAvg
open Finset Classical MmsTrio
noncomputable section

variable {α : Type} [DecidableEq α]
def minimal (v : Rule α) := ∀ C, mms_self_dual C v.W → v.C ⊆ C
abbrev V (α : Type) [DecidableEq α] := {v : Rule α // minimal v}

lemma core (w : Finset α → Prop) (C : Finset α) (h : mms_self_dual C w) :
    ∃ v : V α, v.val.W = w := by
  let T := C.powerset.filter fun A => mms_self_dual A w
  obtain ⟨A,m,le⟩ := exists_min_image T card (show T.Nonempty from
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩)
  obtain ⟨a,b⟩ := mem_filter.mp m
  refine ⟨⟨⟨A,w,b⟩,?_⟩,rfl⟩
  intro B g
  change mms_self_dual B w at g
  have c : mms_self_dual (A ∩ B) w := by
    refine ⟨h.1,fun S => (g.2 _).trans ?_⟩
    rw [show (A ∩ B) \ S = A ∩ (B \ S) from by ext; simp; tauto,mms_self_dual_local b]
  have l := le (A ∩ B) (mem_filter.mpr
    ⟨mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp a)),c⟩)
  change A ⊆ B
  have e : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left l
  exact (show A ⊆ A ∩ B from e.ge).trans inter_subset_right

variable {u v w x y z t : V α} {X Y Z : Finset (V α)}
lemma same (e : x.val.W = y.val.W) : x = y := by
  have a := x.property y.val.C (e.symm ▸ y.val.dual)
  have b := y.property x.val.C (e ▸ x.val.dual)
  apply Subtype.ext
  rcases x with ⟨⟨cx,wx,hx⟩,ax⟩
  rcases y with ⟨⟨cy,wy,hy⟩,ay⟩
  change cx ⊆ cy at a
  change cy ⊆ cx at b
  change wx=wy at e
  cases Subset.antisymm a b
  cases e
  rfl

def Sep (X : Finset (V α)) := ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X → x ≠ y → Disjoint x.val.C y.val.C
abbrev Apart (x y : V α) := Disjoint x.val.C y.val.C
abbrev ToC (x y : V α) := arrow x.val y.val
def Fail (x y z : V α) := ¬Pack x.val y.val z.val
lemma full (x : V α) : x.val.W x.val.C := (mms_self_dual_full x.val.dual).2.1

lemma aneq (d : Apart x y) : x ≠ y := by
  rintro rfl
  exact clash _ (full x) (full x) d
lemma offC (d : Apart x y) : ¬ ToC x y := fun h => clash _ (full x) h d
lemma no_two (a : ToC x y) (b : ToC x z) (d : Apart y z) : False := clash _ a b d
lemma eq_to (s : Sep Y) (i : y ∈ Y) (j : z ∈ Y) (a : ToC x y) (b : ToC x z) : y=z :=
  byContradiction fun h => no_two a b (s i j h)
lemma Sep.sub (s : Sep Y) (h : X ⊆ Y) : Sep X := fun _ i _ j => s (h i) (h j)

lemma both (e : x ≠ y) :
    ∃ S T, x.val.W S ∧ y.val.W T ∧ S ⊆ x.val.C ∧ T ⊆ y.val.C ∧ Disjoint S T := by
  obtain ⟨S,a,b⟩ := pair x.val y.val (fun h => e (same h))
  exact ⟨_,_,(mms_self_dual_local x.val.dual _).mpr a,b,inter_subset_left,sdiff_subset,
    (off _ _).symm.mono_left inter_subset_right⟩

lemma Fail.cyc (h : Fail x y z) : Fail y z x := by
  rintro ⟨A,B,C,a,b,c,d,e,f⟩
  exact h ⟨C,A,B,c,a,b,e.symm,f.symm,d⟩
lemma Fail.rev (h : Fail x y z) : Fail y x z := by
  rintro ⟨A,B,C,a,b,c,d,e,f⟩
  exact h ⟨B,A,C,b,a,c,d.symm,f,e⟩
lemma Fail.sw (h : Fail x y z) : Fail x z y := h.rev.cyc
lemma Fail.need (h : Fail x y z) {S T} (a : x.val.W S) (b : y.val.W T) (d : Disjoint S T) :
    z.val.W (S ∪ T) := by
  by_contra no
  have w := off z.val.C (S ∪ T)
  exact h ⟨_,_,_,a,b,rest _ no,d,
    w.symm.mono_left subset_union_left,w.symm.mono_left subset_union_right⟩

lemma Fail.inside (h : Fail x y z) {S : Finset α} (p : z.val.W S)
    (d : Disjoint x.val.C S) (f : Disjoint y.val.C S) : x=y := by
  by_contra ne
  obtain ⟨_,_,a,b,r,s,e⟩ := both ne
  exact h ⟨_,_,_,a,b,p,e,d.mono_left r,f.mono_left s⟩

lemma Fail.hit (h : Fail x y z) (d : Apart x z) (e : y ≠ z) : ToC x y := by
  obtain ⟨_,_,a,b,r,s,g⟩ := both e
  by_contra u
  exact h ⟨_,_,_,rest _ u,a,b,(off _ _).mono_right r,d.mono sdiff_subset s,g⟩

lemma Fail.asym (h : Fail x y z) (a : ToC x y) (b : ¬ToC y x) : ToC z y := by
  have v := (mms_self_dual_local x.val.dual _).mpr a
  have c := h.need v (rest _ b) ((off _ _).symm.mono_left inter_subset_left)
  exact wins _ c (union_subset inter_subset_right sdiff_subset)

lemma Fail.orient (h : Fail x y z) (a : ¬ToC x y) (b : ¬ToC y z) : ToC z x := by
  by_contra c
  exact h ⟨_,_,_,rest _ a,rest _ b,rest _ c,(off _ _).mono_right sdiff_subset,
    (off _ _).symm.mono_left sdiff_subset,(off _ _).mono_right sdiff_subset⟩

lemma Fail.blind (h : Fail x y z) (h' : Fail x t z) (d : Apart y t) (e : x ≠ z)
    (a : ¬ToC y x) (b : ¬ToC y z) : ToC t z := by
  have u : Bad x.val z.val y.val := ⟨fun f => e (same f),
    fun f => b (by rw [show z=y from same f]; exact full _),
    fun f => a (by rw [show y=x from same f]; exact full _), h.sw⟩
  obtain ⟨S,hx,hz⟩ := pair _ _ u.1
  let A := ((x.val.C ∩ z.val.C) \ S) ∪ ((x.val.C ∩ y.val.C) \ z.val.C)
  let B := ((z.val.C ∩ x.val.C) \ (z.val.C \ S)) ∪ ((z.val.C ∩ y.val.C) \ x.val.C)
  have p : x.val.W A := swapped u b S hx hz
  have q : z.val.W B := swapped (exchange (cycle u)) a _ hz
    (rest x.val (fun m => clash _ hx m (off _ _).symm))
  have g : Disjoint A B := by
    apply disjoint_left.mpr
    simp only [A,B,mem_sdiff,mem_union,mem_inter]
    tauto
  apply wins _ ((mms_self_dual_local t.val.dual _).mpr (h'.sw.need p q g))
  intro i hi
  have r : i ∉ y.val.C := fun m => disjoint_left.mp d m (mem_inter.mp hi).1
  simp only [A,B,mem_sdiff,mem_union,mem_inter] at hi
  tauto

lemma Fail.twice (h : Fail x y z) (h' : Fail x t z) (d : Apart y t) (e : x ≠ t)
    (a : ¬ToC x z) : ToC y x := by
  by_contra b
  have g := (mms_self_dual_local z.val.dual _).mpr
    (h.need (rest _ a) (rest _ b) ((off _ _).symm.mono_left sdiff_subset))
  have w : z.val.W (y.val.C \ x.val.C) := by
    apply wins _ g
    intro i hi
    obtain ⟨m,s⟩ := mem_inter.mp hi
    rcases mem_union.mp s with v | v
    · exact False.elim ((mem_sdiff.mp v).2 m)
    exact v
  exact e (h'.inside w (off _ _).symm (d.symm.mono_right sdiff_subset))

lemma noFour (xy : x ≠ y) (uv : u ≠ v) (h : Fail x y z) (h' : Fail u v z)
    (p : Apart x u) (q : Apart y v) (r : Apart x v) (s : Apart y u) : False := by
  obtain ⟨A,B,a,b,i,j,f⟩ := both xy
  obtain ⟨C,D,c,e,k,l,g⟩ := both uv
  apply clash _ (h.need a b f) (h'.need c e g)
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨p.mono i k,r.mono i l⟩,s.mono j k,q.mono j l⟩
end
end MmsAvg

namespace MmsAvg
open Finset Classical MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {u v w x y z t k l : V α} {X Y Z R S T : Finset (V α)}

lemma crossed (h : Fail x y z) (h' : Fail u v z) (p : Apart x u) (q : Apart y v)
    (a : ToC y t) (b : ToC v t) (c : Apart x t) (e : Apart u t) : False := by
  have g := (mms_self_dual_local y.val.dual _).mpr a
  have f := (mms_self_dual_local v.val.dual _).mpr b
  apply clash _ (h.need (full _) g (c.mono_right inter_subset_right))
    (h'.need (full _) f (e.mono_right inter_subset_right))
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨p,c.mono_right inter_subset_right⟩, e.symm.mono_left inter_subset_right,
    q.mono inter_subset_left inter_subset_left⟩

def L (Y : Finset (V α)) (x z : V α) := Y.filter fun y => x ≠ y ∧ Fail x y z
lemma ml : y ∈ L Y x z ↔ y ∈ Y ∧ x ≠ y ∧ Fail x y z := mem_filter
lemma Lsub : L Y x z ⊆ Y := filter_subset _ _

def cost (Y : Finset (V α)) (x z : V α) := (L Y x z).card - 1
def score (X Y Z : Finset (V α)) := ∑ z ∈ Z \ X, ∑ x ∈ X \ Z, cost Y x z
def surplus (X Y Z : Finset (V α)) := score X Y Z + ((X \ Z) ∩ Y).card
def budget (X Z : Finset (V α)) := (X \ Z).card * (Z.card-1)

lemma lt_left (s : Sep Y) (g : 1 < (L Y x z).card) (a : ¬ ToC x z) (h : y ∈ L Y x z) :
    ToC y x := by
  obtain ⟨t,m,ne⟩ := exists_mem_ne g y
  exact (ml.mp h).2.2.twice (ml.mp m).2.2 (s (Lsub h) (Lsub m) ne.symm) (ml.mp m).2.1 a
lemma lt_right (s : Sep Y) (g : 1 < (L Y x z).card) (a : ¬ ToC z x) (h : y ∈ L Y x z) :
    ToC y z := by
  obtain ⟨t,m,ne⟩ := exists_mem_ne g y
  have d := s (Lsub h) (Lsub m) ne.symm
  by_cases e : z=t
  · subst t
    exact False.elim (a ((ml.mp h).2.2.cyc.cyc.hit d.symm (ml.mp h).2.1))
  exact (ml.mp h).2.2.cyc.rev.twice (ml.mp m).2.2.cyc.rev d e a

lemma dense (s : Sep Y) (g : 1 < (L Y x z).card) : ToC x z ∨ ToC z x := by
  by_contra! h
  have f (y) (m : y ∈ L Y x z) : ToC x y :=
    byContradiction fun a => h.2 ((ml.mp m).2.2.rev.asym (lt_left s g h.1 m) a)
  exact (Nat.not_le.mpr g) (card_le_one.mpr fun _ m _ u =>
    eq_to s (Lsub m) (Lsub u) (f _ m) (f _ u))

lemma sep_cost (s : Sep Y) (d : Apart x z) : cost Y x z = 0 := by
  have l : (L Y x z).card ≤ 1 :=
    le_of_not_gt fun h => (dense s h).elim (offC d) (offC d.symm)
  unfold cost
  omega

lemma focus (s : Sep Y) (e : x ≠ z) (h : y ∈ L Y x z) (g : t ∈ L Y x z) (ne : y ≠ t)
    (nt : ¬ToC t z) (ny : ¬ToC y z) : ToC y x :=
  byContradiction fun a => nt ((ml.mp h).2.2.blind (ml.mp g).2.2
    (s (Lsub h) (Lsub g) ne) e a ny)

lemma ex (s : Sep X) (g : x ∈ X) (a : t ∈ X) (n : t ≠ x) : ¬ ToC t x := offC (s a g n)

lemma outside (i : x ∈ X \ Z) (j : z ∈ Z \ X) : x ≠ z :=
  fun e => (mem_sdiff.mp i).2 (e.symm ▸ (mem_sdiff.mp j).1)
lemma equal_diff (e : X.card = Z.card) : (X \ Z).card = (Z \ X).card := by
  have p := card_sdiff_add_card_inter X Z
  have q := card_sdiff_add_card_inter Z X
  rw [inter_comm] at q
  omega

end
end MmsAvg

namespace MmsAvg
open Finset Classical MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {u v w x y z t k l : V α} {X Y Z R S T : Finset (V α)}
lemma sparseSum {β : Type} {A : Finset β} {f : β → ℕ} {r : ℕ}
    (le : ∀ i ∈ A, f i ≤ r)
    (uniq : ∀ i ∈ A, ∀ j ∈ A, 0 < f i → 0 < f j → i = j) :
    ∑ i ∈ A, f i ≤ r := by
  by_cases a : ∃ i ∈ A, 0 < f i
  · obtain ⟨i,m,t⟩ := a
    rw [sum_eq_single_of_mem i m (by
      intro j hj ne
      exact Nat.eq_zero_of_not_pos fun u => ne (uniq j hj i m u t))]
    exact le i m
  push Not at a
  rw [sum_eq_zero (fun i m => Nat.eq_zero_of_le_zero (a i m))]
  exact Nat.zero_le _

lemma sumNat {β : Type} {A : Finset β} (r : ℕ) : (∑ _i ∈ A, r) = A.card*r := by simp
lemma sumBound {β : Type} {A : Finset β} {f : β → ℕ} {r : ℕ}
    (le : ∀ i ∈ A, f i ≤ r) : (∑ i ∈ A, f i) ≤ A.card*r :=
  (sum_le_sum le).trans_eq (sumNat r)
lemma countIf {β : Type} (A : Finset β) (p : β → Prop) [DecidablePred p] :
    (∑ i ∈ A, if p i then 1 else 0) = (A.filter p).card := by
  rw [←sum_filter]; simp

lemma twoPick {A B : Finset (V α)} (a : 1 < A.card) (b : 1 < B.card) :
    ∃ i ∈ A, ∃ j ∈ B, i ≠ j := by
  obtain ⟨i,m⟩ := card_pos.mp (Nat.zero_lt_of_lt a)
  obtain ⟨j,r,ne⟩ := exists_mem_ne b i
  exact ⟨i,m,j,r,ne.symm⟩

def targeters (A Y : Finset (V α)) (x : V α) := (Y \ A).filter fun y => ToC y x
lemma mtar : y ∈ targeters X Y x ↔ (y ∈ Y ∧ y ∉ X) ∧ ToC y x := by
  simp only [targeters,mem_filter,mem_sdiff]

lemma off_group (sx : Sep X) (sy : Sep Y) (sz : Sep Z)
    (ak : k ∈ Z) (f : ∀ y ∈ Y, ToC y k) (ix : x ∈ X \ Z) :
    (∑ z ∈ (Z \ X).erase k, cost Y x z) ≤ (targeters (X \ Z) Y x).card - 1 := by
  apply sparseSum
  · intro z hz
    obtain ⟨ne,iz⟩ := mem_erase.mp hz
    unfold cost
    by_cases b : 1 < (L Y x z).card
    · have no (y) (h : y ∈ L Y x z) : ¬ ToC y z := fun a =>
        ne (eq_to sz (mem_sdiff.mp iz).1 ak a (f _ (Lsub h)))
      apply Nat.sub_le_sub_right
      apply card_le_card
      intro y h
      obtain ⟨t,m,e⟩ := exists_mem_ne b y
      have a := focus sy (outside ix iz) h m e.symm (no _ m) (no _ h)
      exact mtar.mpr ⟨⟨Lsub h,fun r => (ml.mp h).2.1
        (eq_to sx (mem_sdiff.mp ix).1 (mem_sdiff.mp r).1 a (full y))⟩,a⟩
    omega
  intro z hz w hw p q
  by_contra ne
  unfold cost at p q
  obtain ⟨y,h,t,m,e⟩ := twoPick (A:=L Y x z) (B:=L Y x w) (by omega) (by omega)
  obtain ⟨a,b⟩ := mem_erase.mp hz
  obtain ⟨c,d⟩ := mem_erase.mp hw
  have j := (mem_sdiff.mp b).1
  have i := (mem_sdiff.mp d).1
  exact crossed (ml.mp h).2.2.cyc.rev (ml.mp m).2.2.cyc.rev (sz j i ne)
    (sy (Lsub h) (Lsub m) e) (f _ (Lsub h)) (f _ (Lsub m)) (sz j ak a) (sz i ak c)

lemma omit_group (sx : Sep X) (sy : Sep Y) (a : 3 ≤ X.card) (k x : V α) (h : x ∈ X) :
    ∃ i ∈ X, ((targeters X Y x) ∩ L Y i k).card ≤ 1 := by
  have t : 1 < (X.erase x).card := by rw [card_erase_of_mem h]; omega
  obtain ⟨i,m,j,r,e⟩ := twoPick t t
  obtain ⟨p,u⟩ := mem_erase.mp m
  obtain ⟨q,v⟩ := mem_erase.mp r
  by_contra! no
  obtain ⟨y,b,z,c,ne⟩ := twoPick (no i u) (no j v)
  obtain ⟨b1,b2⟩ := mem_inter.mp b
  obtain ⟨c1,c2⟩ := mem_inter.mp c
  exact crossed (ml.mp b2).2.2 (ml.mp c2).2.2 (sx u v e)
    (sy (Lsub b2) (Lsub c2) ne) (mtar.mp b1).2 (mtar.mp c1).2 (sx u h p) (sx v h q)

end
end MmsAvg

namespace MmsAvg
open Finset Classical MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {u v w x y z t k l : V α} {X Y Z R S T : Finset (V α)}

lemma sum_trim {β : Type} (A : Finset β) (f : β → ℕ) :
    (∑ i ∈ A, (f i - 1)) ≤ (∑ i ∈ A, f i) - 1 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    omega

lemma pay_row (sx : Sep X) (q : 2 ≤ Y.card) (mi : x ∈ X)
    (S : Finset (V α)) (inc : S ⊆ X)
    (hS : ∀ u ∈ S, (targeters X Y u ∩ L Y x k).card ≤ 1) :
    (∑ u ∈ S, ((targeters X Y u).card - 1)) + (if x ∈ Y then 1 else 0) +
      cost Y x k ≤ Y.card - 1 := by
  let D := L Y x k
  let R := fun u => targeters X Y u \ D
  let W := S.biUnion R
  have dis : (S : Set (V α)).PairwiseDisjoint R := by
    intro i m j r ne
    apply disjoint_left.mpr
    intro w a b
    exact ne (eq_to sx (inc m) (inc r) (mtar.mp (mem_sdiff.mp a).1).2
      (mtar.mp (mem_sdiff.mp b).1).2)
  have wi (v) (hv : v ∈ W) : v ∈ Y ∧ v ∉ X ∧ v ∉ D := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    obtain ⟨p,s⟩ := mem_sdiff.mp hi
    exact ⟨(mtar.mp p).1.1,(mtar.mp p).1.2,s⟩
  have dd : Disjoint W D := disjoint_left.mpr fun v a => (wi v a).2.2
  have su : W ∪ D ⊆ Y := union_subset (fun _ h => (wi _ h).1) Lsub
  have size : W.card + D.card + (if x ∈ Y then 1 else 0) ≤ Y.card := by
    rw [←card_union_of_disjoint dd]
    split
    · rename_i mx
      have e : x ∉ W ∪ D := fun a => (mem_union.mp a).elim
        (fun p => (wi _ p).2.1 mi) (fun p => (ml.mp p).2.1 rfl)
      have b := card_le_card (insert_subset mx su)
      rwa [card_insert_of_notMem e] at b
    simp only [add_zero]; exact card_le_card su
  have bound : (∑ u ∈ S, ((targeters X Y u).card - 1)) ≤ W.card := by
    rw [show W.card = ∑ u ∈ S, (R u).card from card_biUnion dis]
    refine sum_le_sum fun i m => ?_
    have p := card_sdiff_add_card_inter (targeters X Y i) D
    have r := hS i m
    change (targeters X Y i ∩ D).card ≤ 1 at r
    unfold R
    omega
  change _ + (D.card - 1) ≤ _
  by_cases e : D = ∅
  · have u := sum_trim S (fun i => (targeters X Y i).card)
    have t : W.card = ∑ i ∈ S, (targeters X Y i).card := by
      rw [show W.card = ∑ u ∈ S, (R u).card from card_biUnion dis]
      simp [R,e]
    rw [←t] at u
    split <;> rename_i h <;> simp only [h, if_true,if_false] at size <;> omega
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  omega

lemma pay_plane (sx : Sep X) (sy : Sep Y) (a : 3 ≤ X.card) (q : 2 ≤ Y.card) (k : V α) :
    (∑ x ∈ X, ((targeters X Y x).card - 1)) + (X ∩ Y).card +
      (∑ x ∈ X, cost Y x k) ≤ X.card * (Y.card-1) := by
  let S i := X.filter fun x => (targeters X Y x ∩ L Y i k).card ≤ 1
  let b x := (targeters X Y x).card - 1
  have main := sumBound (A:=X) (fun i m =>
    pay_row (k:=k) sx q m (S i) (filter_subset _ _) (fun _ r => (mem_filter.mp r).2))
  rw [sum_add_distrib,sum_add_distrib,countIf,show (X.filter fun i => i ∈ Y) = X ∩ Y
    from by ext; simp] at main
  have le : (∑ x ∈ X, b x) ≤ ∑ i ∈ X, ∑ x ∈ S i, b x := by
    simp only [S,sum_filter]
    rw [sum_comm (s:=X) (t:=X)]
    refine sum_le_sum fun x m => ?_
    obtain ⟨i,r,v⟩ := omit_group sx sy a k x m
    exact le_trans (le_of_eq (if_pos v).symm)
      (single_le_sum (f:=fun i => if (targeters X Y x ∩ L Y i k).card ≤ 1 then b x else 0)
        (fun _ _ => Nat.zero_le _) r)
  exact (Nat.add_le_add_right (Nat.add_le_add_right le _) _).trans main

lemma group_bound (sx : Sep X) (sy : Sep Y) (sz : Sep Z) (a : 3 ≤ (X \ Z).card)
    (q : 2 ≤ Y.card) (mk : k ∈ Z) (f : ∀ y ∈ Y, ToC y k) :
    surplus X Y Z ≤ (X \ Z).card * (Y.card - 1) := by
  have p := pay_plane (sx.sub sdiff_subset) sy a q k
  have h := sum_le_sum (s:=X \ Z) fun x m => off_group sx sy sz mk f m
  rw [sum_comm] at h
  have le : score X Y Z ≤ (∑ x ∈ X \ Z, cost Y x k) +
      ∑ z ∈ (Z \ X).erase k, ∑ x ∈ X \ Z, cost Y x z := by
    unfold score
    by_cases m : k ∈ Z \ X
    · exact le_of_eq (add_sum_erase _ _ m).symm
    rw [erase_eq_of_notMem m]
    exact Nat.le_add_left _ _
  unfold surplus
  omega
end
end MmsAvg

namespace MmsAvg
open Finset Classical MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {u v w x y z t k l : V α} {X Y Z R S T : Finset (V α)}

def fee (A R : Finset (V α)) := if R.card = 1 ∧ (A ∩ R).Nonempty then 1 else 0

def Mix (X R S : Finset (V α)) (z : V α) :=
  ∃ x ∈ X, (L R x z).Nonempty ∧ (L S x z).Nonempty

lemma mix_mark (sx : Sep X) (m : Mix (X \ Z) R S z) (hz : z ∈ Z)
    (f : R.card=1 ∧ ((X \ Z) ∩ R).Nonempty) : ∃ y ∈ R, ToC y z := by
  obtain ⟨x,mx,⟨y,p⟩,_⟩ := m
  obtain ⟨v,b⟩ := f.2
  have eq : v = y := card_le_one.mp f.1.le _ (mem_inter.mp b).2 _ (Lsub p)
  subst v
  have d := sx (mem_sdiff.mp mx).1 (mem_sdiff.mp (mem_inter.mp b).1).1 (ml.mp p).2.1
  exact ⟨y,Lsub p,(ml.mp p).2.2.rev.sw.hit d.symm
    (fun e => (mem_sdiff.mp mx).2 (e ▸ hz))⟩

lemma mix_cost (sx : Sep X) (sz : Sep Z) (eq : X.card=Z.card) (a : 3 ≤ (X \ Z).card)
    (R S : Finset (V α)) :
    (∑ z ∈ Z \ X, if Mix (X \ Z) R S z then 1 else 0) +
        fee (X \ Z) R + fee (X \ Z) S ≤ (X \ Z).card := by
  have one (P Q : Finset (V α)) (f : P.card=1 ∧ ((X \ Z) ∩ P).Nonempty) :
      (∑ z ∈ Z \ X, if Mix (X \ Z) P Q z then 1 else 0) ≤ 1 := by
    rw [countIf]
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨p,b⟩ := mem_filter.mp hi
    obtain ⟨q,c⟩ := mem_filter.mp hj
    obtain ⟨u,m,h⟩ := mix_mark sx b (mem_sdiff.mp p).1 f
    obtain ⟨v,n,g⟩ := mix_mark sx c (mem_sdiff.mp q).1 f
    have e : u=v := card_le_one.mp f.1.le _ m _ n
    subst v
    exact eq_to sz (mem_sdiff.mp p).1 (mem_sdiff.mp q).1 h g
  have flip (z) : Mix (X \ Z) R S z ↔ Mix (X \ Z) S R z := by simp only [Mix,and_comm (a:=(L R _ _).Nonempty)]
  unfold fee
  by_cases r : R.card=1 ∧ ((X \ Z) ∩ R).Nonempty
  · have := one R S r
    split_ifs <;> omega
  by_cases s : S.card=1 ∧ ((X \ Z) ∩ S).Nonempty
  · have v := one S R s
    simp_rw [← flip] at v
    rw [if_neg r,if_pos s]
    omega
  rw [if_neg r,if_neg s,countIf]
  have h := card_filter_le (Z \ X) (fun z => Mix (X \ Z) R S z)
  have g := equal_diff eq
  simp only [add_zero]; exact h.trans_eq g.symm

lemma split_score (sx : Sep X) (sy : Sep (R ∪ S)) (d : Disjoint R S)
    (p : ∀ y ∈ R, ∀ t ∈ S, ∀ z ∈ Z, ¬(ToC y z ∧ ToC t z)) :
    score X (R ∪ S) Z ≤ score X R Z + score X S Z +
      ∑ z ∈ Z \ X, if Mix (X \ Z) R S z then 1 else 0 := by
  unfold score
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro z hz
  let F (x : V α) := if (L R x z).Nonempty ∧ (L S x z).Nonempty then 1 else 0
  have one (x : V α) (hx : x ∈ X \ Z) :
      cost (R ∪ S) x z ≤ cost R x z + cost S x z + F x := by
    have g : L (R ∪ S) x z = L R x z ∪ L S x z := filter_union _ _ _
    have c := card_union_of_disjoint (d.mono (Lsub (x:=x) (z:=z)) (Lsub (x:=x) (z:=z)))
    unfold cost F
    simp only [g,c,← card_pos]
    split <;> omega
  have want (x) (hx : x ∈ X \ Z) (e : 0 < F x) :
      Mix (X \ Z) R S z ∧ ToC z x := by
    unfold F at e
    split at e
    · rename_i g
      refine ⟨⟨x,hx,g⟩,?_⟩
      obtain ⟨⟨y,hy⟩,⟨t,ht⟩⟩ := g
      have j : y ∈ L (R ∪ S) x z :=
        ml.mpr ⟨mem_union_left _ (Lsub hy),(ml.mp hy).2⟩
      have k : t ∈ L (R ∪ S) x z :=
        ml.mpr ⟨mem_union_right _ (Lsub ht),(ml.mp ht).2⟩
      have big : 1 < (L (R ∪ S) x z).card := one_lt_card.mpr
        ⟨y,j,t,k,fun a => disjoint_left.mp d (Lsub hy) (a.symm ▸ Lsub ht)⟩
      exact byContradiction fun no => p y (Lsub hy) t (Lsub ht) z (mem_sdiff.mp hz).1
        ⟨lt_right sy big no j,lt_right sy big no k⟩
    omega
  have l : ∑ x ∈ X \ Z, F x ≤ (if Mix (X \ Z) R S z then 1 else 0) := by
    apply sparseSum
    · intro x hx
      by_cases e : 0 < F x
      · rw [if_pos (want x hx e).1]
        unfold F; split <;> omega
      omega
    intro x hx y hy e f
    exact eq_to sx (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 (want x hx e).2 (want y hy f).2
  have h := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib] at h
  exact h.trans (Nat.add_le_add_left l _)

end
end MmsAvg

namespace MmsAvg
open Finset Classical MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {u v w x y z t k l : V α} {X Y Z R S T : Finset (V α)}

lemma cut_groups (sz : Sep Z) (q : 2 ≤ Y.card)
    (no : ¬∃ k ∈ Z, ∀ y ∈ Y, ToC y k) :
    ∃ R S, R.Nonempty ∧ S.Nonempty ∧ Y = R ∪ S ∧ Disjoint R S ∧
      ∀ y ∈ R, ∀ t ∈ S, ∀ z ∈ Z, ¬(ToC y z ∧ ToC t z) := by
  obtain ⟨y,m⟩ := card_pos.mp (show 0 < Y.card by omega)
  by_cases f : ∃ z ∈ Z, ToC y z
  · obtain ⟨z,u,v⟩ := f
    have fail : ¬ ∀ i ∈ Y, ToC i z := fun h => no ⟨z,u,h⟩
    push Not at fail
    obtain ⟨i,a,b⟩ := fail
    refine ⟨Y.filter (fun x => ToC x z),Y.filter (fun x => ¬ToC x z),
      ⟨_,mem_filter.mpr ⟨m,v⟩⟩,⟨_,mem_filter.mpr ⟨a,b⟩⟩,(filter_union_filter_not_eq _ _).symm,
      disjoint_left.mpr fun _ r t => (mem_filter.mp t).2 (mem_filter.mp r).2,?_⟩
    rintro x r t s k h ⟨p,g⟩
    exact (mem_filter.mp s).2 ((eq_to sz h u p (mem_filter.mp r).2) ▸ g)
  obtain ⟨t,a,b⟩ := exists_mem_ne (show 1 < Y.card from q) y
  refine ⟨{y},Y.erase y,singleton_nonempty _,⟨t,mem_erase.mpr ⟨b,a⟩⟩,by simp [m],by simp,?_⟩
  intro x r _ _ z u v
  rw [mem_singleton.mp r] at v
  exact f ⟨z,u,v.1⟩

lemma groups_bound (sx : Sep X) (sy : Sep Y) (sz : Sep Z)
    (e : X.card=Z.card) (a : 3 ≤ (X \ Z).card) :
    surplus X Y Z ≤ (X \ Z).card * (Y.card - 1) + fee (X \ Z) Y := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases q : 2 ≤ Y.card
    · by_cases yes : ∃ k ∈ Z, ∀ y ∈ Y, ToC y k
      · obtain ⟨k,m,f⟩ := yes
        exact (group_bound sx sy sz a q m f).trans (Nat.le_add_right _ _)
      obtain ⟨R,S,m,r,eq,d,p⟩ := cut_groups sz q yes
      have j : R.card + S.card = Y.card := eq ▸ (card_union_of_disjoint d).symm
      have rm := card_pos.mpr m
      have sr := card_pos.mpr r
      have b : R ⊆ Y := eq.symm ▸ subset_union_left
      have c : S ⊆ Y := eq.symm ▸ subset_union_right
      have l := ih R (ssubset_iff_of_subset b |>.mpr (by
        obtain ⟨t,f⟩ := r
        exact ⟨t,c f,fun w => disjoint_left.mp d w f⟩)) (sy.sub b)
      have h := ih S (ssubset_iff_of_subset c |>.mpr (by
        obtain ⟨t,f⟩ := m
        exact ⟨t,b f,fun w => disjoint_left.mp d f w⟩)) (sy.sub c)
      have u := split_score sx (show Sep (R ∪ S) from eq ▸ sy) d p
      have v := mix_cost sx sz e a R S
      have cap : (X \ Z).card * (Y.card - 1) =
        (X \ Z).card * (R.card - 1) + (X \ Z).card * (S.card - 1) + (X \ Z).card := by
        rw [show Y.card - 1 = (R.card - 1)+(S.card - 1)+1 by omega,mul_add,mul_add,mul_one]
      rw [cap]
      have di : ((X \ Z) ∩ Y).card = ((X \ Z) ∩ R).card + ((X \ Z) ∩ S).card := by
        rw [eq,inter_union_distrib_left,card_union_of_disjoint (d.mono inter_subset_right inter_subset_right)]
      rw [←eq] at u
      unfold surplus at *
      omega
    have g : score X Y Z = 0 := by
      apply sum_eq_zero
      intro z _
      apply sum_eq_zero
      intro x _
      unfold cost
      have p := card_le_card (Lsub (Y:=Y) (x:=x) (z:=z))
      omega
    have p : ((X \ Z) ∩ Y).card ≤ Y.card := card_le_card inter_subset_right
    rw [surplus,g]
    unfold fee
    split
    · omega
    rename_i no
    rw [←card_pos] at no
    omega

lemma small_bound (n : 3 ≤ Z.card) (e : X.card = Z.card) (f : Y.card = Z.card) (a : (X \ Z).card ≤ 1) :
    surplus X Y Z ≤ budget X Z := by
  have z := equal_diff e
  by_cases h : (X \ Z).card = 0
  · have w : X \ Z = ∅ := card_eq_zero.mp h
    simp [surplus,budget,score,w]
  obtain ⟨i,m⟩ := card_eq_one.mp (show (X \ Z).card = 1 by omega)
  obtain ⟨j,r⟩ := card_eq_one.mp (show (Z \ X).card = 1 by omega)
  have p := card_le_card (Lsub (Y:=Y) (x:=i) (z:=j))
  simp only [surplus,budget,score,m,r,card_singleton,one_mul,sum_singleton,cost]
  by_cases v : i ∈ Y
  · have w : L Y i j ⊆ Y.erase i := fun _ h => mem_erase.mpr ⟨(ml.mp h).2.1.symm,Lsub h⟩
    have t := card_le_card w
    rw [card_erase_of_mem v] at t
    have q : 1 < Y.card := by omega
    rw [inter_eq_left.mpr (singleton_subset_iff.mpr v),card_singleton]
    omega
  simp only [show {i} ∩ Y = (∅ : Finset (V α)) from by ext; simp; grind,card_empty]
  omega
end
end MmsAvg

open MmsAvg Finset Classical

theorem mms_projection_two_exception {α : Type} [DecidableEq α]
    {X Y Z : Finset (MmsAvg.V α)} (sx : MmsAvg.Sep X) (sy : MmsAvg.Sep Y) (sz : MmsAvg.Sep Z)
    (n : 3 ≤ Z.card) (e : X.card = Z.card) (f : Y.card = Z.card)
    (bad : MmsAvg.budget X Z < MmsAvg.surplus X Y Z) : (X \ Z).card = 2 := by
  have g := groups_bound sx sy sz e
  by_cases h : 3 ≤ (X \ Z).card
  · have b := g h
    rw [fee,if_neg (by rintro ⟨a,_⟩; omega),f,add_zero] at b
    exact False.elim ((not_lt.mpr b) bad)
  have v : ¬ (X \ Z).card ≤ 1 := fun l => (not_lt.mpr (small_bound n e f l)) bad
  omega
