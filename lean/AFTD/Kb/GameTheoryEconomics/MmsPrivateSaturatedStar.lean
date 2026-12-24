import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairContactReserve
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerMatching
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerCover

/-!
# mms_private_saturated_star

Topic: fair_division   Node: 0e6527e3b0e4

Provenance: helper lemma. Additional constraint toward OP-4106, IN-2718. Eliminates the abstract obstruction mms_private_graph_obstruction for n at least two. See state/campaigns/subadditive_half_mms/session8.md, How to distinguish the paired groups.

Suppose k fixed classes have private wins, and classes in each of two groups are disjoint. Each alternative has a private winning part and an extra part. The extra parts are disjoint across alternatives and avoid all fixed private wins. Each alternative is blocked by its own row of at least k+2 disjoint tests, meaning every pair of simultaneous allocations for that alternative and all fixed rules share a used good in every test. A vertex is adjacent to an alternative if for every split of its extra part, the vertex can win on one side augmented by its own private part on either of two distinct tests of that row. Suppose the second group has size q at least three. If there are q distinct alternatives all of whose neighbors in the first group are confined to the same single vertex, every vertex of the second group is a neighbor of at least one of these q alternatives. The two groups can be exchanged.
-/

set_option maxHeartbeats 1600000
namespace MmsPins
open Finset
open scoped Classical
noncomputable section

variable {ι β α τ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
variable [Fintype ι] [Fintype τ] {B : Board ι β α} {a e f : β} {x y : ι}
variable {E : β → τ → Finset α} {i j : τ} {Z : Finset α} {b : Bool}

def redPart (B : Board ι β α) (E : β → τ → Finset α) (a : β) (Z : Finset α)
    (i : τ) (x : ι) (U H : Finset α) :=
  choices (B.W x) U H (E a i) true ∧ U ⊆ B.C x ∧ H ⊆ U ∧ H ⊆ Z ∪ B.P x ∧
    U ∩ E a i ⊆ (B.p a ∪ B.P x) ∪ Z ∧ ¬ hot (B.W x) (B.p a ∩ U) (B.P x) (E a)

lemma coverPart (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ¬ works B a (E a))
    (ok : ∀ x, ∃ U H, if B.c x = b then redPart B E a Z i x U H else blue B E a Z i x U H) :
    False := by
  choose U H valid using ok
  have r (x) (h : B.c x = b) : redPart B E a Z i x (U x) (H x) := by
    simpa only [if_pos h] using valid x
  have t (x) (h : B.c x ≠ b) : blue B E a Z i x (U x) (H x) := by
    simpa only [if_neg h] using valid x
  have out (x) : U x ⊆ B.C x := by
    by_cases h : B.c x = b
    · exact (r x h).2.1
    exact (t x h).2.1
  have hu (x) : H x ⊆ U x := by
    by_cases h : B.c x = b
    · exact (r x h).2.2.1
    exact (t x h).2.2.1
  let c := fun x => decide (B.c x = b)
  have avail (x) : choices (B.W x) (U x) (H x) (E a i) (c x) := by
    by_cases h : B.c x = b
    · simpa [c,h] using (r x h).1
    simpa [c,h] using (t x h).1
  let R := (univ.filter (fun x => B.c x = b)).biUnion U
  have take := share size (ds a) bad b (B.p a \ R) (by
    intro x p q
    apply (r x p).2.2.2.2.2
    refine project (B:=B) (E:=E) (a:=a) (x:=x) ?_ q
    intro z m u
    obtain ⟨k,l⟩ := mem_sdiff.mp u
    have w : z ∈ R := Classical.byContradiction fun n => l (mem_sdiff.mpr ⟨k,n⟩)
    obtain ⟨y,d,e⟩ := mem_biUnion.mp w
    have eq : x = y := Classical.byContradiction fun n =>
      disjoint_left.mp (B.paint x y n (p.trans (mem_filter.mp d).2.symm)) m (out y e)
    exact mem_inter.mpr ⟨k,eq.symm ▸ e⟩)
  let A := (B.p a \ R) ∪ B.Q a
  have ag : choices (B.Z a) A (B.Q a) (E a i) true := by
    obtain ⟨j,n,v⟩ := take.next i
    have p := B.pq a
    have d := ds a n
    refine single (B.ready a) v subset_union_right ?_ ?_ (by simp)
    all_goals
      simp only [A,subset_iff,disjoint_left,mem_inter,mem_union,mem_sdiff] at p d ⊢
      grind
  have side (x) (p : B.c x = b) : Disjoint (U x) A := by
    refine disjoint_union_right.mpr ⟨?_,(B.free a x).symm.mono_left (out x)⟩
    exact disjoint_left.mpr fun _ h m => (mem_sdiff.mp m).2
      (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,p⟩,h⟩)
  have old (x y) (n : x ≠ y) (d : B.c x = B.c y) : Disjoint (U x) (U y) :=
    (B.paint _ _ n d).mono (out x) (out y)
  refine bad (finish B i U H c A true avail ag ?_ ?_ ?_ out
    (fun x p => side x (of_decide_eq_true p)))
  · intro x y n
    have v := (B.apart n).mono_right (out y)
    by_cases h : B.c x = B.c y
    · exact (old _ _ n h).mono_left (hu x)
    by_cases p : B.c x = b
    · have q : B.c y ≠ b := fun e => h (p.trans e.symm)
      exact (disjoint_union_left.mpr ⟨(t y q).2.2.2.1.symm,v⟩).mono_left (r x p).2.2.2.1
    have q : B.c y = b := by cases e : B.c x <;> cases f : B.c y <;> cases b <;> grind
    have u := (t x p).2.2.2.2.1
    have m := (t x p).2.2.2.2.2
    have k := (r y q).2.2.2.2.1
    have j := (B.apart n.symm).symm.mono_left ((hu x).trans (out x))
    have tZ := (t x p).2.2.2.1.mono_left (hu x)
    simp only [subset_iff,disjoint_left,mem_inter,mem_union] at u m k j v tZ ⊢
    grind
  · intro x y n h
    have l : ∀ x y b : Bool, decide (x = b) = decide (y = b) → x = y := by decide
    exact old x y n (l _ _ _ h)
  intro x
  by_cases p : B.c x = b
  · exact (side x p).mono_left (hu x)
  exact disjoint_union_right.mpr ⟨(t x p).2.2.2.2.1.mono_right sdiff_subset,
    (B.free a x).symm.mono_left ((hu x).trans (out x))⟩

lemma splitGrant (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (n : e ≠ a) (sub : Z ⊆ B.p e)
    (p : hot (B.W x) Z (B.P x) (E e))
    (q : hot (B.W x) (B.p e \ E a i) (B.P x) (E e)) :
    ∃ U H, redPart B E a Z i x U H := by
  let U := cutPool B x e (E a i) ∪ (B.C x ∩ (Z ∪ B.P x))
  let H := B.C x ∩ (Z ∪ B.P x)
  obtain ⟨r,_,_,u,_⟩ := p
  obtain ⟨s,t,w⟩ := q.next r
  let L := B.C x ∩ (Z ∪ (B.P x ∩ E e r))
  let M := B.C x ∩ ((B.p e \ E a i) ∪ (B.P x ∩ E e s))
  have lh : L ⊆ H := inter_subset_inter Subset.rfl (union_subset_union Subset.rfl inter_subset_left)
  have ok : choices (B.W x) U H (E a i) true := by
    refine ⟨fun b => if b then M else L,?_,?_,?_,?_,?_⟩
    · rintro (_|_)
      · exact (mms_self_dual_local (B.dual x) _).mpr u
      exact (mms_self_dual_local (B.dual x) _).mpr w
    · rintro (_|_)
      · exact lh.trans subset_union_right
      exact (inter_subset_inter Subset.rfl
        (union_subset_union Subset.rfl inter_subset_left)).trans subset_union_left
    · rintro (_|_) v
      · exact lh
      exact (v rfl).elim
    · exact inter_subset_left.trans lh
    have d := ds e t
    have z := B.stay e x
    simp only [M,L,disjoint_left,mem_inter,mem_sdiff,mem_union,Bool.false_eq_true,↓reduceIte] at d z ⊢
    grind
  have arms := B.sep n
  have sep := B.stay a x
  refine ⟨U,H,ok,union_subset inter_subset_left inter_subset_left,subset_union_right,
    inter_subset_right,?_,?_⟩
  · simp only [U,cutPool,subset_iff,mem_inter,mem_union,mem_sdiff]
    grind
  rintro ⟨l,m,d,p,q⟩
  have h := ds a d
  apply ((B.dual x).2 _).mp p
  apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr q)
  simp only [U,cutPool,disjoint_left,subset_iff,mem_inter,mem_union,mem_sdiff] at sub arms h sep ⊢
  grind

lemma onePartial (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (apart : Disjoint Z (B.p a))
    (supply : strong B E a x → ∃ e, e ≠ a ∧ Z ⊆ B.p e ∧ strong B E e x ∧ hot (B.W x) Z (B.P x) (E e))
    (p : ¬ ∃ U H, redPart B E a Z i x U H)
    (q : ¬ ∃ U H, redPart B E a Z j x U H) : i = j := by
  by_contra ne
  have d := ds a ne
  by_cases g : strong B E a x
  · obtain ⟨f,l,s,h,w⟩ := supply g
    obtain ⟨k,_,_,r,_⟩ := (h (E a i)).resolve_right (fun m => p (splitGrant ds l s w m))
    obtain ⟨l,n,t⟩ := ((h (E a j)).resolve_right
      (fun m => q (splitGrant ds l s w m))).next k
    have o := ds f n
    have v := B.stay f x
    apply ((B.dual x).2 _).mp r
    apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr t)
    simp only [subset_iff,disjoint_left,mem_inter,mem_sdiff,mem_union] at o v d ⊢
    grind
  have changeRed (m : τ) (v : ∃ U H, red B E a Z m x U H) :
      ∃ U H, redPart B E a Z m x U H := by
    obtain ⟨U,H,u,c,k,l,d,w⟩ := v
    exact ⟨U,H,u,c,k,l,d.trans subset_union_left,w⟩
  exact ne (redOnce ds apart (fun t => (g t).elim) (mt (changeRed i) p) (mt (changeRed j) q))

lemma partialBill (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ¬ works B a (E a)) (apart : Disjoint Z (B.p a))
    (stay : ∀ x, Disjoint Z (B.P x))
    (supply : ∀ x, B.c x = b → strong B E a x → ∃ e, e ≠ a ∧ Z ⊆ B.p e ∧ strong B E e x ∧ hot (B.W x) Z (B.P x) (E e)) :
    ∃ x, B.c x ≠ b ∧ charged B E a Z x := by
  by_contra! ns
  let fail : Option ι → τ → Prop
    | none, _ => False
    | some y, j => if B.c y = b then ¬ ∃ U H, redPart B E a Z j y U H else bill B E a Z y j
  have uniq : ∀ x, ∀ i j, fail x i → fail x j → i = j := by
    rintro (_|x) i j u v
    · exact False.elim u
    by_cases h : B.c x = b
    · simp only [fail,if_pos h] at u v
      exact onePartial ds apart (supply x h) u v
    simp only [fail,if_neg h] at u v
    exact Classical.byContradiction fun n => ns x h ⟨i,j,n,u,v⟩
  obtain ⟨i,r⟩ := pick size fail uniq
  apply coverPart (i:=i) (b:=b) (Z:=Z) size ds bad
  intro x
  have u := r (some x)
  by_cases h : B.c x = b
  · simpa only [fail,if_pos h,not_not] using u
  simp only [fail,if_neg h] at u ⊢
  exact blueOffer (stay x) u


def fixedEndpoint (B : Board ι β α) (E : β → τ → Finset α) (e : β) (x y : ι) :=
  hot (B.W x) (B.p e ∩ B.C y) (B.P x) (E e)

lemma fixedUnique (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    {z : ι} (u : B.c y ≠ b) (v : B.c z ≠ b)
    (p : fixedEndpoint B E e x y) (q : fixedEndpoint B E e x z) : y = z := by
  by_contra n
  have g := B.paint y z n ((show ∀ u v b : Bool, u ≠ b → v ≠ b → u = v by decide) _ _ _ u v)
  obtain ⟨i,_,_,r,_⟩ := p
  obtain ⟨j,m,t⟩ := hot.next q i
  have d := ds e m
  have l := B.stay e x
  apply ((B.dual x).2 _).mp r
  apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr t)
  simp only [subset_iff,disjoint_left,mem_inter,mem_sdiff,mem_union] at l g d ⊢
  grind

def opponent (B : Board ι β α) (b : Bool) := univ.filter (fun y => B.c y ≠ b)
def invoice (B : Board ι β α) (E : β → τ → Finset α) (a : β) (b : Bool) (e : β) (y : ι) :=
  B.c y ≠ b ∧ ¬ strong B E a y ∧ charged B E a (B.p e) y

lemma distinctBill (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (ea : e ≠ a) (fa : f ≠ a) (p : invoice B E a b e y)
    (q : invoice B E a b f y) : e = f := by
  by_contra n
  apply singleBill (B:=B) (a:=a) (x:=y) (L:={e}) (K:={f}) ds
    (by simp [ea.symm]) (by simp [fa.symm]) (by simp [n])
  · simpa using p.2.2
  simpa using q.2.2

lemma getBill (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ¬ works B a (E a))
    (single : ∀ z, B.c z = b → strong B E a z → z = x)
    (ea : e ≠ a) (win : strong B E e x) (sub : Z ⊆ B.p e)
    (hotZ : hot (B.W x) Z (B.P x) (E e)) :
    ∃ y, invoice B E a b e y ∧ charged B E a Z y := by
  obtain ⟨y,d,t⟩ := partialBill (B:=B) (a:=a) (b:=b) size ds bad ((B.sep ea).mono_left sub)
    (fun y => (B.stay e y).mono_left sub) (by
      intro z l p
      rw [single z l p]
      exact ⟨e,ea,sub,win,hotZ⟩)
  have h := weakBill ds ((B.sep ea).mono_left sub) ((B.stay e y).mono_left sub) t
  refine ⟨y,⟨d,h,?_⟩,t⟩
  obtain ⟨i,j,n,p,q⟩ := t
  exact ⟨i,j,n,(B.dual y).1 _ _ (union_subset_union sub Subset.rfl) p,
    (B.dual y).1 _ _ (union_subset_union sub Subset.rfl) q⟩

lemma hits (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (q : charged B E a Z y) (d : Disjoint (B.C y) Z) : False := by
  obtain ⟨i,j,n,p,u⟩ := q
  have h := ds a n
  unfold bill at p u
  apply ((B.dual y).2 _).mp p
  apply (B.dual y).1 _ _ _ ((mms_self_dual_local (B.dual y) _).mpr u)
  simp only [subset_iff,disjoint_left,mem_inter,mem_sdiff,mem_union] at d h ⊢
  grind

variable {J : Finset β}

lemma closedStar (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ∀ e, ¬ works B e (E e)) (ha : a ∈ J)
    (num : J.card = (opponent B b).card)
    (single : ∀ e ∈ J, ∀ z, B.c z = b → strong B E e z → z = x) :
    ∃ g : β → ι, Set.InjOn g (↑J) ∧ J.image g = opponent B b ∧ strong B E a (g a) ∧
      ∀ e ∈ J, e ≠ a → B.c (g e) ≠ b ∧ fixedEndpoint B E e x (g e) := by
  have win (e) (u : e ∈ J) : strong B E e x := by
    obtain ⟨z,t,w⟩ := both size ds (bad e) b
    exact single e u z t w ▸ w
  obtain ⟨y,t,r⟩ := both size ds (bad a) (!b)
  have give (e) : ∃ z, (e = a → z = y) ∧ (e ∈ J → e ≠ a → invoice B E a b e z) := by
    by_cases h : e ∈ J ∧ e ≠ a
    · have g := win e h.1
      have p : hot (B.W x) (B.p e) (B.P x) (E e) := by
        rcases g ∅ with d|d
        · exact project (B:=B) (E:=E) (a:=e) (x:=x) (fun _ _ l => (mem_inter.mp l).1) d
        simpa using d
      obtain ⟨z,k,_⟩ := getBill size ds (bad a) (single a ha) h.2 g Subset.rfl p
      exact ⟨z,fun l => (h.2 l).elim,fun _ _ => k⟩
    exact ⟨y,fun _ => rfl,fun m n => (h ⟨m,n⟩).elim⟩
  choose g u v using give
  have k : strong B E a (g a) := by rw [u a rfl]; exact r
  have hitOnly (e) (m : e ∈ J) (z) (d : invoice B E a b e (g z)) (n : e ≠ a)
      (l : z ∈ J) : e = z := by
    by_cases h : z = a
    · subst z
      exact (d.2.1 k).elim
    exact distinctBill ds n h d (v z l h)
  have inj : Set.InjOn g (↑J) := by
    intro e m f n q
    by_cases h : e = a
    · by_cases j : f = a
      · exact h.trans j.symm
      exact (hitOnly f n e (q.symm ▸ v f n j) j m).symm
    exact hitOnly e m f (q ▸ v e m h) h n
  have all : J.image g = opponent B b := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z m
      obtain ⟨e,l,rfl⟩ := mem_image.mp m
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_cases h : e = a
      · rw [u e h,t]
        exact Bool.not_ne_self _
      exact (v _ l h).1
    rw [card_image_of_injOn inj,num]
  refine ⟨g,inj,all,k,?_⟩
  intro e m n
  refine ⟨(v _ m n).1,?_⟩
  have w := win e m
  rcases w (B.C (g e)) with p|p
  · exact p
  obtain ⟨z,o,h⟩ := getBill size ds (bad a) (single a ha) n w sdiff_subset p
  have mem : z ∈ J.image g := by rw [all]; exact mem_filter.mpr ⟨mem_univ _,o.1⟩
  obtain ⟨f,l,rfl⟩ := mem_image.mp mem
  have eq := hitOnly e m f o n l
  subst f
  exact (hits ds h sdiff_disjoint.symm).elim

lemma saturatedStar (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ∀ e, ¬ works B e (E e))
    (num : J.card = (opponent B b).card) (many : 3 ≤ J.card)
    (single : ∀ e ∈ J, ∀ z, B.c z = b → strong B E e z → z = x) :
    ∀ y, B.c y ≠ b → ∃ e ∈ J, strong B E e y := by
  intro y p
  by_contra! no
  have other (a) (m : a ∈ J) : ∃ e ∈ J, e ≠ a ∧ fixedEndpoint B E e x y := by
    obtain ⟨g,_,all,k,h⟩ := closedStar size ds bad m num single
    have mem : y ∈ J.image g := by rw [all]; exact mem_filter.mpr ⟨mem_univ _,p⟩
    obtain ⟨e,l,rfl⟩ := mem_image.mp mem
    have n : e ≠ a := by intro q; subst e; exact no a m k
    exact ⟨e,l,n,(h e l n).2⟩
  obtain ⟨a,m⟩ := card_pos.mp (show 0 < J.card by omega)
  obtain ⟨e,u,_,v⟩ := other a m
  obtain ⟨f,l,n,t⟩ := other e u
  have lt : ({e,f} : Finset β).card < J.card := by
    have h := card_insert_le e ({f} : Finset β)
    rw [card_singleton] at h
    omega
  obtain ⟨r,w,o⟩ := not_subset.mp (show ¬ J ⊆ {e,f} from fun q => lt.not_ge (card_le_card q))
  obtain ⟨g,inj,_,_,h⟩ := closedStar size ds bad w num single
  obtain ⟨c,d⟩ := h e u (by grind)
  obtain ⟨s,k⟩ := h f l (by grind)
  exact n (inj l u ((fixedUnique ds s p k t).trans (fixedUnique ds c p d v).symm))

end
end MmsPins

theorem mms_private_saturated_star {ι β α τ : Type}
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
    ∀ (b : Bool) (x : ι) (J : Finset β), J.card = (Finset.univ.filter fun y => c y ≠ b).card →
      3 ≤ J.card → (∀ e ∈ J, ∀ z, c z = b → F e z → z = x) →
      ∀ y, c y ≠ b → ∃ e ∈ J, F e y := by
  intro size dual own apart paint sep stay pq free guest ready ds bad
  let B : MmsPins.Board ι β α :=
    ⟨C,P,W,c,p,fun _ => ∅,Q,Z,dual,own,apart,paint,sep,stay,pq,free,guest,ready⟩
  dsimp only
  intro b x J count many single
  exact MmsPins.saturatedStar (B:=B) (x:=x) (b:=b) size ds bad count many single
