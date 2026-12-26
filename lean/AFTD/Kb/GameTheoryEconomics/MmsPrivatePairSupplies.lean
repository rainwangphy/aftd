import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairContactReserve
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerMatching
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerCover
import AFTD.Kb.GameTheoryEconomics.MmsPrivateSaturatedStar
import AFTD.Kb.GameTheoryEconomics.MmsPrivateCoordinatedCuts
import AFTD.Kb.GameTheoryEconomics.MmsPrivateTwoPackings

/-!
# mms_private_pair_supplies

Topic: fair_division   Node: f8e30f5d1f28

Provenance: helper lemma. Helper for the private advance choice problem mms_private_many_contact_reserve, OP-4106 IN-2739. See state/campaigns/subadditive_half_mms/session10.md.

Fix types of fixed players, labels, goods and tests, all with decidable equality. The players, labels and tests are finite and there are at least two more tests than players. Each player x has a finite class C x, a monotone self-dual rule W x on it, and a winning subset P x missing every other class. Players have Boolean colors and classes within each color are pairwise disjoint. A label e has an extra part p e and a disjoint private part Q e, both finite, and a monotone self-dual rule Z e on their union winning on Q e. Each Q e misses every fixed class. Extra parts are pairwise disjoint and avoid all P x. For each e fix a row E e of pairwise disjoint finite tests that blocks e. This means no test in the row has two allocations, each consisting of pairwise disjoint wins for the players and e, whose occupied unions have disjoint traces on that test. A set H is active at x for e if adding P x restricted to either of two distinct tests of E e gives x a win. Write F e x for strength, meaning every cut of p e into two complementary pieces has an active side. There is a relation R on two labels and a player, such that R a h y implies h differs from a and y is weak at a. For each a and y at most one h qualifies. If h is strong at x and two comparisons a and e both differ from h and each has no strong player of x's color other than possibly x, then some y of the other color satisfies both R a h y and R e h y. For every guest label and disjoint sets of labels for the two colors omitting the guest, for each player r there is a different player x whose color set contains neither a label strong at x nor two labels u,v with R u v x.
-/

set_option maxHeartbeats 1600000
namespace MmsPins
open Finset
open scoped Classical
noncomputable section
variable {ι β α τ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
variable [Fintype ι] [Fintype τ] {B : Board ι β α} {a e h : β} {x y r : ι}
variable {E : β → τ → Finset α} {i j : τ} {Z K I J : Finset α} {b : Bool}

def due (B : Board ι β α) (E : β → τ → Finset α) (a h : β) (y : ι) :=
  ∀ I J : Finset α, Disjoint I J →
    charged B E a (B.p h \ I) y ∨ charged B E a (B.p h \ J) y

lemma fullCharge (d : due B E a h y) : charged B E a (B.p h) y := by
  simpa using d ∅ ∅ (by simp)

lemma dueOr (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (n : h ≠ e)
    (w : ∀ I J : Finset α, Disjoint I J →
      charged B E a (B.p h \ I) y ∨ charged B E e (B.p h \ J) y) :
    due B E a h y := by
  intro I J ij
  by_contra! p
  have t (S : Finset α) (k : ¬ charged B E a (B.p h \ S) y) :
      charged B E e (B.p h ∩ S) y := by
    have v := (w S (B.p h \ S) sdiff_disjoint.symm).resolve_left k
    rwa [sdiff_sdiff_self_left] at v
  obtain ⟨r,_,_,u,_⟩ := t _ p.1
  obtain ⟨l,m,v⟩ := hot.next (V:=B.W y) (H:=B.p h ∩ J)
    (P:=B.p e ∪ B.P y) (E:=E e) (t _ p.2) r
  have d := ds e m
  have s := B.sep n
  have g := B.stay h y
  unfold bill at u
  apply ((B.dual y).2 _).mp u
  apply (B.dual y).1 _ _ _ ((mms_self_dual_local (B.dual y) _).mpr v)
  simp only [subset_iff,disjoint_left,mem_inter,mem_sdiff,mem_union] at d ij s g ⊢
  grind

lemma twinDue (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ∀ a, ¬ works B a (E a))
    (sa : ∀ z, B.c z = b → strong B E a z → z = x)
    (se : ∀ z, B.c z = b → strong B E e z → z = x)
    (sh : strong B E h x) (ha : h ≠ a) (he : h ≠ e) :
    ∃ y, B.c y ≠ b ∧ due B E a h y ∧ due B E e h y := by
  let g (t : Bool) := if t then e else a
  obtain ⟨y,c,u⟩ := manyTrims size ds bad b {x} (fun _ => h) g (by simp)
    (by simp [sh]) (by intro _ _ t; cases t <;> simp [g,ha,he])
    (by
      intro t z m w
      cases t
      · exact mem_singleton.mpr (sa _ m w)
      exact mem_singleton.mpr (se _ m w))
  have cross (I J : Finset α) (d : Disjoint I J) :
      charged B E a (B.p h \ I) y ∨ charged B E e (B.p h \ J) y := by
    let T (t : Bool) := if t then J else I
    have k : Pairwise fun i j => Disjoint (T i) (T j) := by
      rintro (_|_) (_|_) n <;> first | exact (n rfl).elim | exact d | exact d.symm
    obtain ⟨t,_,v⟩ := u T k
    have l : charged B E (g t) (B.p h \ T t) y := by
      refine chargeOn ?_ v
      intro z _ m
      simp only [singleton_biUnion,mem_sdiff,mem_inter] at m ⊢
      exact ⟨m.1.2,m.2⟩
    cases t
    · exact Or.inl l
    exact Or.inr l
  exact ⟨y,c,dueOr ds he cross,dueOr ds ha (fun _ _ d => (cross _ _ d.symm).symm)⟩

def paid (B : Board ι β α) (E : β → τ → Finset α) (L : Finset β) (x : ι) :=
  (∃ h ∈ L, strong B E h x) ∨ (∃ a ∈ L, ∃ h ∈ L, h ≠ a ∧ due B E a h x)

def provides (B : Board ι β α) (L : Finset β) (x : ι) :=
  B.C x ∩ (L.biUnion B.p ∪ B.P x)

def doubleAt (B : Board ι β α) (L : Finset β) (x : ι) (I : Finset α) :=
  ∃ S T, S ⊆ provides B L x ∧ T ⊆ provides B L x ∧
    B.W x S ∧ B.W x T ∧ Disjoint (S ∩ I) T

variable {L : Finset β}

lemma twoOn (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (pool : Z ∪ K ⊆ L.biUnion B.p ∪ B.P x)
    (d : Disjoint Z K) (w : hot (B.W x) (Z \ I) K (E a)) : doubleAt B L x I := by
  obtain ⟨i,j,n,p,q⟩ := w
  have k (r) : B.C x ∩ (Z \ I ∪ (K ∩ E a r)) ⊆ provides B L x :=
    inter_subset_inter Subset.rfl ((union_subset_union sdiff_subset inter_subset_left).trans pool)
  refine ⟨_,_,k i,k j,(mms_self_dual_local (B.dual x) _).mpr p,
    (mms_self_dual_local (B.dual x) _).mpr q,?_⟩
  have m := ds a n
  simp only [disjoint_left,mem_inter,mem_sdiff,mem_union] at d m ⊢
  grind

lemma payOnce (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (pay : paid B E L x) (ij : Disjoint I J)
    (p : ¬ doubleAt B L x I) (q : ¬ doubleAt B L x J) : False := by
  rcases pay with ⟨h,u,s⟩|⟨a,u,h,v,n,s⟩
  · have sub : B.p h ∪ B.P x ⊆ L.biUnion B.p ∪ B.P x :=
      union_subset_union (fun z k => mem_biUnion.mpr ⟨h,u,k⟩) Subset.rfl
    exact trimOnce ds s ij (fun w => p (twoOn ds sub (B.stay h x) w))
      (fun w => q (twoOn ds sub (B.stay h x) w))
  have sub : B.p h ∪ (B.p a ∪ B.P x) ⊆ L.biUnion B.p ∪ B.P x := by
    rw [← union_assoc]
    exact union_subset_union (union_subset (fun z k => mem_biUnion.mpr ⟨h,v,k⟩)
      (fun z k => mem_biUnion.mpr ⟨a,u,k⟩)) Subset.rfl
  have d := disjoint_union_right.mpr ⟨B.sep n,B.stay h x⟩
  rcases s _ _ ij with w|w
  · exact p (twoOn (a:=a) ds sub d w)
  exact q (twoOn (a:=a) ds sub d w)

lemma payBlocked (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ¬ works B a (E a)) (U : Bool → Finset β)
    (apart : Disjoint (U false) (U true)) (omitA : ∀ b, a ∉ U b)
    (r : ι) : ∃ x, x ≠ r ∧ ¬ paid B E (U (B.c x)) x := by
  by_contra! all
  let D := E a
  let R := fun x t => if x = r then expensive B a D t
    else ¬ doubleAt B (U (B.c x)) x (D t)
  have once (x) (_ : x ∈ (univ : Finset ι)) (i j : τ) (v : R x i) (w : R x j) : i = j := by
    by_cases n : x = r
    · simp only [R,if_pos n] at v w
      exact pay (ds a) v w
    simp only [R,if_neg n] at v w
    exact Classical.byContradiction fun d => payOnce ds (all x n) (ds a d) v w
  obtain ⟨T,m,u⟩ := leave univ R once
  have lt : 1 < (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ _)]
    simp only [card_univ] at m ⊢
    omega
  obtain ⟨i,p,j,q,n⟩ := one_lt_card.mp lt
  let V := fun x => provides B (U (B.c x)) x
  have sep (x) : Disjoint (V x) (B.p a) := by
    exact (disjoint_union_left.mpr ⟨away (omitA _),(B.stay a x).symm⟩).mono_left inter_subset_right
  have allsep (x y : ι) (h : x ≠ y) : Disjoint (V x) (V y) := by
    by_cases c : B.c x = B.c y
    · exact (B.paint x y h c).mono inter_subset_left inter_subset_left
    have l : Disjoint (U (B.c x)) (U (B.c y)) := by
      cases s : B.c x <;> cases t : B.c y <;> first | exact (c (s.trans t.symm)).elim | exact apart | exact apart.symm
    refine disjoint_left.mpr ?_
    intro z g k
    obtain ⟨o,p⟩ := mem_inter.mp g
    obtain ⟨w,q⟩ := mem_inter.mp k
    have v := (mem_union.mp p).resolve_right fun e => disjoint_left.mp (B.apart h) e w
    have u := (mem_union.mp q).resolve_right fun e => disjoint_left.mp (B.apart h.symm) e o
    obtain ⟨e,t,d⟩ := mem_biUnion.mp v
    obtain ⟨f,b,s⟩ := mem_biUnion.mp u
    exact disjoint_left.mp (B.sep (show e ≠ f from fun eq =>
      disjoint_left.mp l t (eq.symm ▸ b))) d s
  have ok (t) (v : t ∈ univ \ T) : ¬ expensive B a D t := by
    simpa [R] using u t (mem_sdiff.mp v).2 r (mem_univ _)
  have pack (t s) (b : Bool) (vt : t ∈ univ \ T) (vs : s ∈ univ \ T) :
      MmsTurn.Pack B a (univ.erase r) b (B.p a \ D s) (D t) V V := by
    have g : B.Z a ((B.p a \ D s) ∪ (B.Q a \ D t)) := by
      have w := reduce (B.guest a) (show ¬ B.Z a ((B.p a ∩ D s) ∪ (B.Q a ∩ D t)) from
        avoid (ok s vs) (ok t vt))
      apply (B.guest a).1 _ _ _ w
      simp only [subset_iff,mem_sdiff,mem_union,mem_inter]
      grind
    refine ⟨sdiff_subset,g,fun _ _ => inter_subset_left,fun _ _ => Subset.rfl,
      fun x _ y _ => allsep x y,fun x _ => (sep x).mono_right sdiff_subset,
      fun x _ _ => (sep x).mono_right sdiff_subset,?_,?_⟩
    · intro x _ z l
      exact (disjoint_left.mp (sep x) (mem_inter.mp l).1 (mem_inter.mp l).2).elim
    intro x m
    have v : doubleAt B (U (B.c x)) x (D t) := by
      simpa [R,(mem_erase.mp m).1] using u t (mem_sdiff.mp vt).2 x (mem_univ _)
    obtain ⟨A,H,d,k,w,l,h⟩ := v
    refine ⟨fun b => if b then H else A,?_,?_,?_,?_,?_⟩
    · rintro (_|_) <;> assumption
    · rintro (_|_) <;> assumption
    · rintro (_|_) _ <;> assumption
    · exact inter_subset_left.trans d
    exact h
  exact bad (MmsTurn.transfer (r:=r) (i:=i) (j:=j) (D:=D) (pack i j true p q)
    (pack j i false q p) rfl (ds a n) sdiff_disjoint sdiff_disjoint (by simp))

end
end MmsPins

theorem mms_private_pair_supplies {ι β α τ : Type}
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
    ∃ R : β → β → ι → Prop,
      (∀ a h y, R a h y → h ≠ a ∧ ¬ F a y) ∧
      (∀ a h k y, R a h y → R a k y → h = k) ∧
      (∀ a e h x, h ≠ a → h ≠ e → F h x →
        (∀ z, c z = c x → F a z → z = x) →
        (∀ z, c z = c x → F e z → z = x) →
          ∃ y, c y ≠ c x ∧ R a h y ∧ R e h y) ∧
      ∀ (a : β) (U : Bool → Finset β), Disjoint (U false) (U true) → (∀ b, a ∉ U b) →
        ∀ r, ∃ x, x ≠ r ∧
          (∀ h ∈ U (c x), ¬ F h x) ∧ (∀ e ∈ U (c x), ∀ h ∈ U (c x), ¬ R e h x) := by
  classical
  intro size dual own apart paint sep stay pq free guest ready ds bad
  let B : MmsPins.Board ι β α :=
    ⟨C,P,W,c,p,fun _ => ∅,Q,Z,dual,own,apart,paint,sep,stay,pq,free,guest,ready⟩
  let R := fun a h y => h ≠ a ∧ MmsPins.due B E a h y
  have weak (a h y) (m : R a h y) : ¬ MmsPins.strong B E a y :=
    MmsPins.weakBill ds (B.sep m.1) (B.stay h y) (MmsPins.fullCharge m.2)
  dsimp only
  refine ⟨R,fun a h y t => ⟨t.1,weak a h y t⟩,?_,?_,?_⟩
  · intro a h k y m n
    exact MmsPins.distinctBill (B:=B) (b:= !c y) (y:=y) ds m.1 n.1
      ⟨Bool.not_ne_self _ |>.symm,weak _ _ _ m,MmsPins.fullCharge m.2⟩
      ⟨Bool.not_ne_self _ |>.symm,weak _ _ _ n,MmsPins.fullCharge n.2⟩
  · intro a e h x p q w sa se
    obtain ⟨y,d,s,t⟩ := MmsPins.twinDue (B:=B) (b:=c x) (x:=x) size ds bad sa se w p q
    exact ⟨y,d,⟨p,s⟩,q,t⟩
  intro a U dis out r
  obtain ⟨x,n,t⟩ := MmsPins.payBlocked (B:=B) size ds (bad a) U dis out r
  exact ⟨x,n,fun h l k => t (.inl ⟨h,l,k⟩),
    fun e v h l p => t (.inr ⟨e,v,h,l,p⟩)⟩
