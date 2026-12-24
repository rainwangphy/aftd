import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairContactReserve
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal

/-!
# mms_private_blocker_matching

Topic: fair_division   Node: 14290ee60ec2

Provenance: helper lemma. Step toward OP-4106, IN-2718. The assignment proof in state/campaigns/subadditive_half_mms/session8.md replaces the two-contact hypothesis of mms_private_pair_contact_reserve by a condition on a matching.

Suppose k fixed classes have private wins, and classes in each of two groups are disjoint. Each alternative has a private winning part and an extra part. The extra parts are disjoint across alternatives and avoid all fixed private wins. Each alternative is blocked by its own row of at least k+2 disjoint tests, meaning every pair of simultaneous allocations for that alternative and all fixed rules share a used good in every test. A vertex is adjacent to an alternative if for every split of its extra part, the vertex can win on one side augmented by its own private part on either of two distinct tests of that row. Each alternative has a neighbor in each group, yet after omitting any alternative and any one fixed vertex there is no matching of all remaining vertices to distinct remaining alternatives along these adjacencies.
-/

set_option maxHeartbeats 1800000
namespace MmsPins
open Finset
open scoped Classical
noncomputable section

variable {ι β α τ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
variable [Fintype ι] [Fintype τ] {B : Board ι β α}
variable {a : β} {r x : ι} {f : ι → β} {i j : τ} {D : τ → Finset α}

def offer (B : Board ι β α) (f : ι → β) (a : β) (D : τ → Finset α)
    (b : Bool) (i j : τ) (S : Finset ι) (x : ι) :=
  (B.C x \ (((S.biUnion (B.p ∘ f)) ∪ (if B.c x = b then B.p a else ∅)) \ D j)) \ D i

def meets (B : Board ι β α) (f : ι → β) (a : β) (D : τ → Finset α)
    (b : Bool) (i j : τ) (S : Finset ι) :=
  ∀ x ∉ S, B.W x (offer B f a D b i j S x)

lemma passes (dis : Disjoint (D i) (D j))
    (inj : Set.InjOn f {x | x ≠ r}) (avoidA : ∀ x, x ≠ r → f x ≠ a) :
    ∃ S : Finset ι, r ∉ S ∧ (meets B f a D false i j S ∨ meets B f a D true j i S) := by
  let V := (univ : Finset ι).erase r
  let G := V.powerset.filter (fun S => ∀ x ∈ V \ S, B.W x (offer B f a D false i j S x))
  have inG : V ∈ G := by simp [G]; grind
  obtain ⟨S,u,m⟩ := exists_min_image G card ⟨_,inG⟩
  obtain ⟨s,t⟩ := mem_filter.mp u
  have sub := mem_powerset.mp s
  by_cases h : meets B f a D false i j S
  · exact ⟨S,fun q => (mem_erase.mp (sub q)).1 rfl,Or.inl h⟩
  refine ⟨V \ S,by simp [V],Or.inr ?_⟩
  intro x n
  have lose : ¬ B.W x (offer B f a D false i j S x) := by
    intro w
    by_cases p : x ∈ S
    · apply (card_lt_card (erase_ssubset p)).not_ge
      apply m
      refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),?_⟩
      intro y hy
      have a1 : B.W y (offer B f a D false i j S y) := by
        by_cases z : y = x
        · exact z.symm ▸ w
        exact t y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
          fun v => (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨z,v⟩)⟩)
      apply (B.dual y).1 _ _ _ a1
      exact sdiff_subset_sdiff (sdiff_subset_sdiff Subset.rfl
        (sdiff_subset_sdiff (union_subset_union
          (biUnion_subset_biUnion_of_subset_left _ (erase_subset x S)) Subset.rfl) Subset.rfl))
        Subset.rfl
    have eq : x = r := Classical.byContradiction fun e =>
      n (mem_sdiff.mpr ⟨mem_erase.mpr ⟨e,mem_univ _⟩,p⟩)
    apply h
    intro y q
    by_cases e : y = x
    · exact e.symm ▸ w
    exact t y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨by grind,mem_univ _⟩,q⟩)
  have sep : Disjoint (S.biUnion (B.p ∘ f)) ((V \ S).biUnion (B.p ∘ f)) := by
    apply disjoint_left.mpr
    intro v p q
    obtain ⟨y,k,l⟩ := mem_biUnion.mp p
    obtain ⟨z,c,d⟩ := mem_biUnion.mp q
    obtain ⟨u,g⟩ := mem_sdiff.mp c
    have ne : f y ≠ f z := fun e =>
      g ((inj (mem_erase.mp (sub k)).1 (mem_erase.mp u).1 e) ▸ k)
    exact disjoint_left.mp (B.sep ne) l d
  have free (T : Finset ι) (u : T ⊆ V) : Disjoint (T.biUnion (B.p ∘ f)) (B.p a) := by
    apply disjoint_left.mpr
    intro z p q
    obtain ⟨y,k,l⟩ := mem_biUnion.mp p
    exact disjoint_left.mp (B.sep (avoidA y (mem_erase.mp (u k)).1)) l q
  have left := free S sub
  have right := free (V \ S) sdiff_subset
  apply (B.dual x).1 _ _ _ (reduce (B.dual x) lose)
  cases e : B.c x <;>
    simp only [offer,e,subset_iff,disjoint_left,mem_sdiff,mem_union,notMem_empty,
      Bool.false_eq_true,Bool.true_eq_false,↓reduceIte] at dis sep left right ⊢ <;> grind

def outer (B : Board ι β α) (f : ι → β) (a : β) (T : Finset α)
    (b : Bool) (S : Finset ι) (x : ι) :=
  if x ∈ S then pool B x (f x) else
    B.C x \ (((S.biUnion (B.p ∘ f)) ∪ (if B.c x = b then B.p a else ∅)) \ T)
def inner (B : Board ι β α) (f : ι → β) (T : Finset α) (S : Finset ι) (x : ι) :=
  if x ∈ S then cutPool B x (f x) T else B.P x

lemma applyPass {S : Finset ι} {b : Bool} {E : β → τ → Finset α}
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (inj : Set.InjOn f {x | x ≠ r}) (avoidA : ∀ x, x ≠ r → f x ≠ a)
    (wi : ¬ expensive B a D i) (wj : ¬ expensive B a D j)
    (hi : ∀ x, x ≠ r → hot (B.W x) (B.p (f x) \ D i) (B.P x) (E (f x)))
    (hj : ∀ x, x ≠ r → hot (B.W x) (B.p (f x) \ D j) (B.P x) (E (f x)))
    (m : r ∉ S) (yes : meets B f a D b i j S) : works B a D := by
  let U := outer B f a (D j) b S
  let H := inner B f (D j) S
  let c := fun x => decide (B.c x = b)
  have off {x} (w : x ∈ S) : x ≠ r := fun h => m (h ▸ w)
  have out (x) : U x ⊆ B.C x := by
    unfold U outer
    split
    · exact inter_subset_left
    exact sdiff_subset
  have avail (x) : choices (B.W x) (U x) (H x) (D i) (c x) := by
    by_cases s : x ∈ S
    · simp only [U,H,outer,inner,if_pos s]
      exact doubleGrant (c x) (B := B) (e := f x) (x := x) (D := D)
        (i := i) (j := j) (ds (f x)) (hi x (off s)) (hj x (off s))
    simp only [U,H,outer,inner,if_neg s]
    refine plain _ (B.own x).2 ?_ (yes x s)
    intro y p
    refine mem_sdiff.mpr ⟨(B.own x).1 p,fun l => ?_⟩
    rcases mem_union.mp (mem_sdiff.mp l).1 with h|h
    · obtain ⟨v,_,w⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (B.stay (f v) x) w p
    split at h
    · exact disjoint_left.mp (B.stay a x) h p
    simp at h
  let A := (B.p a \ D j) ∪ B.Q a
  have sub : A ⊆ B.p a ∪ B.Q a := union_subset_union sdiff_subset Subset.rfl
  have ag : choices (B.Z a) A (B.Q a) (D i) true := by
    have no := avoid wj wi
    unfold cost at no
    refine single (B.ready a) (reduce (B.guest a) no) subset_union_right ?_ ?_ (by simp)
    all_goals
      simp only [A,subset_iff,disjoint_left,mem_inter,mem_union,mem_sdiff]
      grind
  refine finish B i U H c A true avail ag ?_ ?_ ?_ out ?_
  · intro x y ne
    have v := (B.apart ne).mono_right (out y)
    unfold H inner
    split
    · next s =>
      apply disjoint_left.mpr
      intro z w l
      have t := (mem_union.mp (mem_inter.mp w).2).resolve_right
        (fun p => disjoint_left.mp v p l)
      obtain ⟨p,g⟩ := mem_sdiff.mp t
      unfold U outer at l
      split at l
      · next r =>
        have eq : f x ≠ f y := fun d => ne (inj (off s) (off r) d)
        exact (mem_union.mp (mem_inter.mp l).2).elim (disjoint_left.mp (B.sep eq) p)
          (disjoint_left.mp (B.stay _ _) p)
      exact (mem_sdiff.mp l).2 (mem_sdiff.mpr ⟨mem_union_left _
        (mem_biUnion.mpr ⟨x,s,p⟩),g⟩)
    exact v
  · intro x y n h
    have u : ∀ a b c : Bool, decide (a = c) = decide (b = c) → a = b := by decide
    exact (B.paint _ _ n (u _ _ _ h)).mono (out x) (out y)
  · intro x
    apply Disjoint.mono_right sub
    have p := disjoint_union_right.mpr
      ⟨(B.stay a x).symm,(B.free a x).symm.mono_left (B.own x).1⟩
    unfold H inner
    split
    · next s =>
      refine disjoint_union_right.mpr ⟨?_,(B.free a x).symm.mono_left inter_subset_left⟩
      exact (disjoint_union_left.mpr ⟨(B.sep (avoidA x (off s))).mono_left sdiff_subset,
        (B.stay a x).symm⟩).mono_left inter_subset_right
    exact p
  intro x t
  have z : B.c x = b := of_decide_eq_true t
  apply disjoint_union_right.mpr
  refine ⟨?_,(B.free a x).symm.mono_left (out x)⟩
  unfold U outer
  split
  · next s =>
    exact (disjoint_union_left.mpr ⟨B.sep (avoidA x (off s)),(B.stay a x).symm⟩).mono
      inter_subset_right sdiff_subset
  simp only [if_pos z,disjoint_left,mem_sdiff,mem_union]
  grind

def strong (B : Board ι β α) (E : β → τ → Finset α) (e : β) (x : ι) :=
  ∀ H : Finset α, hot (B.W x) (B.p e ∩ H) (B.P x) (E e) ∨
    hot (B.W x) (B.p e \ H) (B.P x) (E e)

lemma matched {E : β → τ → Finset α}
    (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (inj : Set.InjOn f {x | x ≠ r}) (avoidA : ∀ x, x ≠ r → f x ≠ a)
    (h : ∀ x, x ≠ r → strong B E (f x) x) : works B a (E a) := by
  let D := E a
  let bad (x : ι) (t : τ) := if x = r then expensive B a D t
    else ¬ hot (B.W x) (B.p (f x) \ D t) (B.P x) (E (f x))
  have one (x) (_ : x ∈ (univ : Finset ι)) (i j : τ) (u : bad x i) (v : bad x j) : i = j := by
    by_cases n : x = r
    · simp only [bad,if_pos n] at u v
      exact pay (ds a) u v
    simp only [bad,if_neg n] at u v
    by_contra ne
    obtain ⟨p,_,_,w,_⟩ := (h x n (D i)).resolve_right u
    obtain ⟨q,m,g⟩ := ((h x n (D j)).resolve_right v).next p
    have dis : Disjoint (D i) (D j) := ds a ne
    have k := ds (f x) m
    have t := B.stay (f x) x
    apply ((B.dual x).2 _).mp w
    apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr g)
    simp only [subset_iff,disjoint_left,mem_inter,mem_union,mem_sdiff] at k dis t ⊢
    grind
  obtain ⟨T,c,w⟩ := leave univ bad one
  have l : 1 < (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ _)]
    simp only [card_univ] at c ⊢
    omega
  obtain ⟨i,u,j,v,ne⟩ := one_lt_card.mp l
  have good (t) (p : t ∈ univ \ T) : (¬ expensive B a D t) ∧
      ∀ x, x ≠ r → hot (B.W x) (B.p (f x) \ D t) (B.P x) (E (f x)) := by
    have z := w t (mem_sdiff.mp p).2
    exact ⟨by simpa [bad] using z r (mem_univ _),fun x n => by
      simpa [bad,n] using z x (mem_univ _)⟩
  obtain ⟨p,q⟩ := good i u
  obtain ⟨y,z⟩ := good j v
  obtain ⟨S,m,o⟩ := passes (B:=B) (D:=D) (i:=i) (j:=j) (ds a ne) inj avoidA
  rcases o with g|g
  · exact applyPass ds inj avoidA p y q z m g
  exact applyPass ds inj avoidA y p z q m g

variable {e : β}

lemma share (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (d : Pairwise fun i j => Disjoint (D i) (D j))
    (bad : ¬ works B e D) (b : Bool) (H : Finset α)
    (no : ∀ x, B.c x = b → ¬ hot (B.W x) (B.p e \ H) (B.P x) D) :
    hot (B.Z e) (B.p e ∩ H) (B.Q e) D := by
  by_contra noZ
  let U (y : ι) := if B.c y = b then B.C y \ (B.p e \ H) else B.C y
  let t (y : ι) := decide (B.c y = b)
  let fail : Option ι → τ → Prop
    | none, j => B.Z e ((B.p e ∩ H) ∪ (B.Q e ∩ D j))
    | some y, j => if B.c y = b then B.W y ((B.p e \ H) ∪ (B.P y ∩ D j))
                   else ¬ B.W y (B.C y \ D j)
  have uniq : ∀ y, ∀ i j, fail y i → fail y j → i = j := by
    rintro (_|y) i j p q
    · exact Classical.byContradiction (fun n => noZ ⟨i,j,n,p,q⟩)
    by_cases z : B.c y = b
    · simp only [fail,if_pos z] at p q
      exact Classical.byContradiction (fun n => no y z ⟨i,j,n,p,q⟩)
    simp only [fail,if_neg z] at p q
    exact uniqueLoss (B.dual y) d p q
  obtain ⟨j,p⟩ := pick size fail uniq
  have out (y) : U y ⊆ B.C y := by
    unfold U
    split
    · exact sdiff_subset
    exact Subset.rfl
  have avail (y) : choices (B.W y) (U y) (B.P y) (D j) (t y) := by
    have r := p (some y)
    by_cases z : B.c y = b
    · simp only [fail,if_pos z] at r
      have a := B.stay e y
      have w := reduce (B.dual y) r
      refine single (B.own y).2 w ?_ ?_ ?_ (by simp [t,z])
      all_goals
        have q := (B.own y).1
        simp only [U,if_pos z,subset_iff,disjoint_left,mem_inter,mem_union,mem_sdiff] at a q ⊢
        grind
    simp only [fail,if_neg z,not_not] at r
    rw [show U y = B.C y from if_neg z]
    exact plain _ (B.own y).2 (B.own y).1 r
  let A := (B.p e \ H) ∪ B.Q e
  have ag : choices (B.Z e) A (B.Q e) (D j) true := by
    have r := p none
    simp only [fail] at r
    refine single (B.ready e) (reduce (B.guest e) r) subset_union_right ?_ ?_ (by simp)
    all_goals
      simp only [A,subset_iff,disjoint_left,mem_inter,mem_union,mem_sdiff]
      grind
  refine bad (finish B j U B.P t A true avail ag
    (fun i k n => (B.apart n).mono_right (out k)) ?_ ?_ out ?_)
  · intro i k n a
    have w : B.c i = B.c k := by
      have v : ∀ a b c : Bool, decide (a = c) = decide (b = c) → a = b := by decide
      exact v _ _ _ a
    exact (B.paint i k n w).mono (out i) (out k)
  · intro y
    exact disjoint_union_right.mpr ⟨(B.stay e y).symm.mono_right sdiff_subset,
      (B.free e y).symm.mono_left (B.own y).1⟩
  intro y a
  have same : B.c y = b := of_decide_eq_true a
  refine disjoint_union_right.mpr ⟨?_,(B.free e y).symm.mono_left (out y)⟩
  rw [show U y = B.C y \ (B.p e \ H) from if_pos same]
  exact sdiff_disjoint


lemma both {E : β → τ → Finset α}
    (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ v, Pairwise fun i j => Disjoint (E v i) (E v j))
    (bad : ¬ works B e (E e)) (b : Bool) : ∃ x, B.c x = b ∧ strong B E e x := by
  by_contra! no
  have splits (x) : ∃ T : Finset α, B.c x = b →
      ¬ (hot (B.W x) (B.p e ∩ T) (B.P x) (E e) ∨ hot (B.W x) (B.p e \ T) (B.P x) (E e)) := by
    by_cases t : B.c x = b
    · obtain ⟨T,g⟩ := not_forall.mp (show ¬ strong B E e x from no x t)
      exact ⟨T,fun _ => g⟩
    exact ⟨∅,fun r => (t r).elim⟩
  choose T v using splits
  let H := (univ.filter (fun x => B.c x = b)).biUnion (fun x => B.C x ∩ T x)
  have same (x) (p : B.c x = b) (z) (w : z ∈ B.C x) : z ∈ H ↔ z ∈ T x := by
    constructor
    · intro q
      obtain ⟨y,u,d⟩ := mem_biUnion.mp q
      have l := (mem_filter.mp u).2
      have g : x = y := Classical.byContradiction fun n =>
        disjoint_left.mp (B.paint x y n (p.trans l.symm)) w (mem_inter.mp d).1
      exact g.symm ▸ (mem_inter.mp d).2
    intro q
    exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,p⟩,mem_inter.mpr ⟨w,q⟩⟩
  have lift (x) (L M : Finset α)
      (k : ∀ z ∈ B.C x, z ∈ L → z ∈ M)
      (p : hot (B.W x) L (B.P x) (E e)) : hot (B.W x) M (B.P x) (E e) := by
    have tr (u) (l : B.W x (L ∪ (B.P x ∩ E e u))) : B.W x (M ∪ (B.P x ∩ E e u)) := by
      apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr l)
      intro z d
      obtain ⟨g,r⟩ := mem_inter.mp d
      exact mem_union.mpr ((mem_union.mp r).imp_left (k _ g))
    obtain ⟨i,j,n,r,s⟩ := p
    exact ⟨i,j,n,tr _ r,tr _ s⟩
  have left := share size (ds e) bad b H (by
    intro x p q
    refine v x p (.inr (lift x _ _ ?_ q))
    intro z w l
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp l).1,mt (same x p z w).mpr (mem_sdiff.mp l).2⟩)
  have right := share size (ds e) bad b (B.p e \ H) (by
    intro x p q
    refine v x p (.inl (lift x _ _ ?_ q))
    intro z w l
    obtain ⟨u,r⟩ := mem_sdiff.mp l
    exact mem_inter.mpr ⟨u,(same x p z w).mp (Classical.byContradiction
      fun n => r (mem_sdiff.mpr ⟨u,n⟩))⟩)
  obtain ⟨i,_,_,u,_⟩ := left
  obtain ⟨j,n,w⟩ := right.next i
  have d := ds e n
  have h := B.pq e
  apply ((B.guest e).2 _).mp u
  apply (B.guest e).1 _ _ _ ((mms_self_dual_local (B.guest e) _).mpr w)
  simp only [disjoint_left,subset_iff,mem_inter,mem_sdiff,mem_union] at d h ⊢
  grind

end
end MmsPins

theorem mms_private_blocker_matching {ι β α τ : Type}
    [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
    [Fintype ι] [Fintype β] [Fintype τ]
    (C P : ι → Finset α) (W : ι → Finset α → Prop) (c : ι → Bool)
    (p : β → Finset α) (Q : β → Finset α) (Z : β → Finset α → Prop)
    (E : β → τ → Finset α) :
    Fintype.card ι + 2 ≤ Fintype.card τ →
    (∀ x, mms_self_dual (C x) (W x)) →
    (∀ x, P x ⊆ C x ∧ W x (P x)) →
    (Pairwise fun x y => Disjoint (P x) (C y)) →
    (∀ x y, x ≠ y → c x = c y → Disjoint (C x) (C y)) →
    (Pairwise fun e f => Disjoint (p e) (p f)) →
    (∀ e x, Disjoint (p e) (P x)) → (∀ e, Disjoint (p e) (Q e)) →
    (∀ e x, Disjoint (Q e) (C x)) →
    (∀ e, mms_self_dual (p e ∪ Q e) (Z e)) → (∀ e, Z e (Q e)) →
    (∀ e, Pairwise fun i j => Disjoint (E e i) (E e j)) →
    (∀ e, ¬ ∃ (j : τ) (S T : Option ι → Finset α),
        (∀ x, W x (S (some x)) ∧ W x (T (some x))) ∧ Z e (S none) ∧ Z e (T none) ∧
        (Pairwise fun x y => Disjoint (S x) (S y)) ∧
        (Pairwise fun x y => Disjoint (T x) (T y)) ∧
        Disjoint ((Finset.univ.biUnion S) ∩ E e j) (Finset.univ.biUnion T)) →
    let active := fun (e : β) (x : ι) (L : Finset α) =>
      ∃ i j, i ≠ j ∧ W x (L ∪ (P x ∩ E e i)) ∧ W x (L ∪ (P x ∩ E e j))
    let F := fun (e : β) (x : ι) =>
      ∀ H : Finset α, active e x (p e ∩ H) ∨ active e x (p e \ H)
    (∀ e b, ∃ x, c x = b ∧ F e x) ∧
    ∀ a r (f : ι → β), Set.InjOn f {x | x ≠ r} →
      (∀ x, x ≠ r → f x ≠ a) → ¬ ∀ x, x ≠ r → F (f x) x := by
  intro size dual own apart paint sep stay pq free guest ready ds bad
  let B : MmsPins.Board ι β α :=
    ⟨C,P,W,c,p,fun _ => ∅,Q,Z,dual,own,apart,paint,sep,stay,pq,free,guest,ready⟩
  refine ⟨fun e b => MmsPins.both (B:=B) (e:=e) size ds (bad e) b,?_⟩
  intro a r f inj extn h
  exact bad a (MmsPins.matched (B:=B) size ds inj extn h)
