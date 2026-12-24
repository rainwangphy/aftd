import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairContactReserve
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerMatching

/-!
# mms_private_blocker_cover

Topic: fair_division   Node: 83c62a4f524f

Provenance: helper lemma. Necessary condition for simultaneous blocking in OP-4106. See state/campaigns/subadditive_half_mms/session8.md, Disjoint covers of a whole color.

Suppose k fixed classes have private wins, and classes in each of two groups are disjoint. Each alternative has a private winning part and an extra part. The extra parts are disjoint across alternatives and avoid all fixed private wins. Each alternative is blocked by its own row of at least k+2 disjoint tests, meaning every pair of simultaneous allocations for that alternative and all fixed rules share a used good in every test. A vertex is adjacent to an alternative if for every split of its extra part, the vertex can win on one side augmented by its own private part on either of two distinct tests of that row. Fix any alternative a and one of the groups. Consider the sets L of other alternatives whose combined neighborhoods cover all neighbors of a in that group. To each L assign a vertex of the opposite group which is not adjacent to a. This assignment can be made so that disjoint L always receive different vertices.
-/

set_option maxHeartbeats 1800000
namespace MmsPins
open Finset
open scoped Classical
noncomputable section
variable {ι β α τ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
variable [Fintype ι] [Fintype τ] {B : Board ι β α} {a e : β} {x : ι}
variable {E : β → τ → Finset α} {i j : τ} {Z : Finset α} {b : Bool}

lemma project {L M : Finset α} (k : ∀ z ∈ B.C x, z ∈ L → z ∈ M)
    (p : hot (B.W x) L (B.P x) (E a)) : hot (B.W x) M (B.P x) (E a) := by
  have tr (u) (l : B.W x (L ∪ (B.P x ∩ E a u))) : B.W x (M ∪ (B.P x ∩ E a u)) := by
    apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr l)
    intro z d
    obtain ⟨g,r⟩ := mem_inter.mp d
    exact mem_union.mpr ((mem_union.mp r).imp_left (k _ g))
  obtain ⟨i,j,n,r,s⟩ := p
  exact ⟨i,j,n,tr _ r,tr _ s⟩

def red (B : Board ι β α) (E : β → τ → Finset α) (a : β) (Z : Finset α)
    (i : τ) (x : ι) (U H : Finset α) :=
  choices (B.W x) U H (E a i) true ∧ U ⊆ B.C x ∧ H ⊆ U ∧ H ⊆ Z ∪ B.P x ∧
    U ∩ E a i ⊆ B.p a ∪ B.P x ∧ ¬ hot (B.W x) (B.p a ∩ U) (B.P x) (E a)

lemma strongTransfer (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (apart : Disjoint Z (B.p a)) (sub : B.p e ⊆ Z)
    (h : hot (B.W x) (B.p e \ E a i) (B.P x) (E e)) :
    ∃ U H, red B E a Z i x U H := by
  let S := cutPool B x e (E a i)
  obtain ⟨r,t,n,p,q⟩ := h
  let T (m) := B.C x ∩ ((B.p e \ E a i) ∪ (B.P x ∩ E e m))
  have g (m) : T m ⊆ S :=
    inter_subset_inter Subset.rfl (union_subset_union Subset.rfl inter_subset_left)
  have ok : choices (B.W x) S S (E a i) true := by
    refine ⟨fun b => if b then T t else T r,?_,?_,?_,?_,?_⟩
    · rintro (_|_)
      · exact (mms_self_dual_local (B.dual x) _).mpr p
      exact (mms_self_dual_local (B.dual x) _).mpr q
    · rintro (_|_) <;> exact g _
    · rintro (_|_) _ <;> exact g _
    · exact inter_subset_left.trans (g r)
    have d := ds e n
    simp only [T,disjoint_left,mem_inter,mem_union,mem_sdiff, Bool.false_eq_true,
      ↓reduceIte] at d ⊢
    grind
  have inside : S ⊆ Z ∪ B.P x :=
    inter_subset_right.trans (union_subset_union (sdiff_subset.trans sub) Subset.rfl)
  refine ⟨S,S,ok,inter_subset_left,Subset.rfl,inside,?_,?_⟩
  · simp only [S,cutPool,subset_iff,mem_inter,mem_union,mem_sdiff]
    grind
  rintro ⟨l,m,o,p,q⟩
  have h := ds a o
  have k := B.stay a x
  apply ((B.dual x).2 _).mp p
  apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr q)
  simp only [disjoint_left,subset_iff,mem_inter,mem_union,mem_sdiff] at inside apart h k ⊢
  grind

lemma coldTransfer (T : Finset α) (u : ¬ hot (B.W x) (B.p a \ T) (B.P x) (E a))
    (v : ¬ B.W x ((B.p a ∩ T) ∪ (E a i \ B.p a))) :
    ∃ U H, red B E a Z i x U H := by
  let S := B.C x \ ((B.p a ∩ T) ∪ (E a i \ B.p a))
  let U := S ∪ B.P x
  have hold := (B.own x).1
  have sep := B.stay a x
  refine ⟨U,B.P x,single (B.own x).2 (reduce (B.dual x) v) subset_union_right
    subset_union_left ?_ (by simp),union_subset sdiff_subset hold,subset_union_right,
    subset_union_right,?_,?_⟩
  · simp only [disjoint_left,mem_sdiff,mem_union,mem_inter] at sep ⊢
    grind
  · simp only [U,S,subset_iff,mem_union,mem_inter,mem_sdiff]
    grind
  exact fun p => u (project (B:=B) (E:=E) (a:=a) (x:=x) (by
    simp only [U,S,disjoint_left,mem_inter,mem_sdiff,mem_union] at sep ⊢
    grind) p)

lemma redOnce (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (apart : Disjoint Z (B.p a))
    (supply : strong B E a x → ∃ e, B.p e ⊆ Z ∧ strong B E e x)
    (p : ¬ ∃ U H, red B E a Z i x U H)
    (q : ¬ ∃ U H, red B E a Z j x U H) : i = j := by
  by_contra ne
  have d := ds a ne
  by_cases g : strong B E a x
  · obtain ⟨f,s,h⟩ := supply g
    obtain ⟨k,_,_,r,_⟩ := (h (E a i)).resolve_right (fun m => p (strongTransfer ds apart s m))
    obtain ⟨l,n,t⟩ := ((h (E a j)).resolve_right
      (fun m => q (strongTransfer ds apart s m))).next k
    have o := ds f n
    have v := B.stay f x
    apply ((B.dual x).2 _).mp r
    apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr t)
    simp only [subset_iff,disjoint_left,mem_inter,mem_sdiff,mem_union] at o v d ⊢
    grind
  obtain ⟨T,h⟩ := not_forall.mp g
  have v := not_or.mp h
  have u : ¬ hot (B.W x) (B.p a \ (B.p a \ T)) (B.P x) (E a) := by
    rw [sdiff_sdiff_self_left]
    exact v.1
  have s := Classical.byContradiction (fun n => p (coldTransfer T v.2 n))
  have t := Classical.byContradiction (fun n => q (coldTransfer _ u n))
  apply ((B.dual x).2 _).mp s
  apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr t)
  simp only [subset_iff,disjoint_left,mem_inter,mem_sdiff,mem_union] at d ⊢
  grind

def blue (B : Board ι β α) (E : β → τ → Finset α) (a : β) (Z : Finset α)
    (i : τ) (x : ι) (U H : Finset α) :=
  choices (B.W x) U H (E a i) false ∧ U ⊆ B.C x ∧ H ⊆ U ∧ Disjoint U Z ∧
    Disjoint H (B.p a) ∧ H ⊆ B.P x ∪ E a i

def bill (B : Board ι β α) (E : β → τ → Finset α) (a : β) (Z : Finset α)
    (x : ι) (i : τ) := B.W x (Z ∪ ((B.p a ∪ B.P x) ∩ E a i))

lemma blueOffer (sep : Disjoint Z (B.P x)) (h : ¬ bill B E a Z x i) :
    ∃ U H, blue B E a Z i x U H := by
  let S := B.C x \ (Z ∪ ((B.p a ∪ B.P x) ∩ E a i))
  let U := S ∪ B.P x
  let H := (S ∩ E a i) ∪ B.P x
  have hold := (B.own x).1
  have g := B.stay a x
  have v : choices (B.W x) U H (E a i) false := by
    refine ⟨fun t => if t then B.P x else S,?_,?_,?_,?_,?_⟩
    · rintro (_|_)
      · exact reduce (B.dual x) h
      exact (B.own x).2
    · rintro (_|_)
      · exact subset_union_left
      exact subset_union_right
    · rintro (_|_) d
      · exact (d rfl).elim
      exact subset_union_right
    · exact subset_union_left
    simp only [S,disjoint_left,mem_inter,mem_sdiff,mem_union,Bool.false_eq_true,↓reduceIte]
    grind
  refine ⟨U,H,v,union_subset sdiff_subset hold,union_subset_union inter_subset_left Subset.rfl,
    ?_,?_,?_⟩
  all_goals
    simp only [S,H,U,subset_iff,disjoint_left,mem_inter,mem_sdiff,mem_union] at g sep ⊢
    grind

lemma coverWorks (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ¬ works B a (E a))
    (ok : ∀ x, ∃ U H, if B.c x = b then red B E a Z i x U H else blue B E a Z i x U H) :
    False := by
  choose U H valid using ok
  have r (x) (h : B.c x = b) : red B E a Z i x (U x) (H x) := by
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
    simp only [subset_iff,disjoint_left,mem_inter,mem_union] at u m k j v ⊢
    grind
  · intro x y n h
    have l : ∀ x y b : Bool, decide (x = b) = decide (y = b) → x = y := by decide
    exact old x y n (l _ _ _ h)
  intro x
  by_cases p : B.c x = b
  · exact (side x p).mono_left (hu x)
  exact disjoint_union_right.mpr ⟨(t x p).2.2.2.2.1.mono_right sdiff_subset,
    (B.free a x).symm.mono_left ((hu x).trans (out x))⟩

def charged (B : Board ι β α) (E : β → τ → Finset α) (a : β) (Z : Finset α)
    (x : ι) := ∃ i j, i ≠ j ∧ bill B E a Z x i ∧ bill B E a Z x j

lemma billExists (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ¬ works B a (E a)) (apart : Disjoint Z (B.p a))
    (stay : ∀ x, Disjoint Z (B.P x))
    (supply : ∀ x, B.c x = b → strong B E a x → ∃ e, B.p e ⊆ Z ∧ strong B E e x) :
    ∃ x, B.c x ≠ b ∧ charged B E a Z x := by
  by_contra! ns
  let fail : Option ι → τ → Prop
    | none, _ => False
    | some y, j => if B.c y = b then ¬ ∃ U H, red B E a Z j y U H else bill B E a Z y j
  have uniq : ∀ x, ∀ i j, fail x i → fail x j → i = j := by
    rintro (_|x) i j u v
    · exact False.elim u
    by_cases h : B.c x = b
    · simp only [fail,if_pos h] at u v
      exact redOnce ds apart (supply x h) u v
    simp only [fail,if_neg h] at u v
    exact Classical.byContradiction fun n => ns x h ⟨i,j,n,u,v⟩
  obtain ⟨i,r⟩ := pick size fail uniq
  apply coverWorks (i:=i) (b:=b) (Z:=Z) size ds bad
  intro x
  have u := r (some x)
  by_cases h : B.c x = b
  · simpa only [fail,if_pos h,not_not] using u
  simp only [fail,if_neg h] at u ⊢
  exact blueOffer (stay x) u

lemma weakBill (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (apart : Disjoint Z (B.p a)) (stay : Disjoint Z (B.P x))
    (b : charged B E a Z x) : ¬ strong B E a x := by
  obtain ⟨i,j,n,p,q⟩ := b
  intro s
  have d := ds a n
  have w := B.stay a x
  unfold bill at p q
  rcases s (E a i) with h|h
  · obtain ⟨k,m,t⟩ := h.next j
    have v := ds a m
    apply ((B.dual x).2 _).mp q
    apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr t)
    simp only [subset_iff,disjoint_left,mem_inter,mem_sdiff,mem_union] at apart stay w d v ⊢
    grind
  obtain ⟨k,m,t⟩ := h.next i
  have v := ds a m
  apply ((B.dual x).2 _).mp p
  apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr t)
  simp only [subset_iff,disjoint_left,mem_inter,mem_sdiff,mem_union] at apart stay w v ⊢
  grind

variable {K L : Finset β}

lemma away (n : a ∉ L) : Disjoint (L.biUnion B.p) (B.p a) := by
  apply disjoint_left.mpr
  intro z u v
  obtain ⟨d,h,k⟩ := mem_biUnion.mp u
  exact disjoint_left.mp (B.sep (show d ≠ a from fun e => n (e ▸ h))) k v

lemma cleanL : Disjoint (L.biUnion B.p) (B.P x) := by
  apply disjoint_left.mpr
  intro z u v
  obtain ⟨d,_,k⟩ := mem_biUnion.mp u
  exact disjoint_left.mp (B.stay d x) k v

lemma singleBill (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (n : a ∉ L) (m : a ∉ K) (w : Disjoint L K)
    (p : charged B E a (L.biUnion B.p) x) (q : charged B E a (K.biUnion B.p) x) : False := by
  obtain ⟨i,_,_,u,_⟩ := p
  obtain ⟨j,y,v⟩ : ∃ j, i ≠ j ∧ bill B E a (K.biUnion B.p) x j := by
    obtain ⟨j,k,g,d,t⟩ := q
    by_cases r : i = j
    · exact ⟨k,r.symm ▸ g,t⟩
    exact ⟨j,r,d⟩
  have a1 := away (B:=B) n
  have a2 := away (B:=B) m
  have t1 := cleanL (B:=B) (x:=x) (L:=L)
  have t2 := cleanL (B:=B) (x:=x) (L:=K)
  have d := ds a y
  have h : Disjoint (L.biUnion B.p) (K.biUnion B.p) := by
    apply disjoint_left.mpr
    intro z r t
    obtain ⟨e,c,l⟩ := mem_biUnion.mp r
    exact disjoint_left.mp (away (B:=B) (disjoint_left.mp w c)) t l
  unfold bill at u v
  apply ((B.dual x).2 _).mp u
  apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr v)
  simp only [subset_iff,disjoint_left,mem_inter,mem_sdiff,mem_union] at a1 a2 t1 t2 d h ⊢
  grind

end
end MmsPins

theorem mms_private_blocker_cover {ι β α τ : Type}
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
    ∀ (a : β) (b : Bool), ∃ g : Finset β → ι,
      ∀ L : Finset β, a ∉ L → (∀ x, c x = b → F a x → ∃ e ∈ L, F e x) →
        c (g L) ≠ b ∧ ¬ F a (g L) ∧
        ∀ K : Finset β, a ∉ K → (∀ x, c x = b → F a x → ∃ e ∈ K, F e x) →
          Disjoint L K → g L ≠ g K := by
  intro size dual own apart paint sep stay pq free guest ready ds bad
  let B : MmsPins.Board ι β α :=
    ⟨C,P,W,c,p,fun _ => ∅,Q,Z,dual,own,apart,paint,sep,stay,pq,free,guest,ready⟩
  dsimp only
  intro a b
  obtain ⟨y,_⟩ := MmsPins.both (B:=B) (e:=a) size ds (bad a) b
  let ok := fun L : Finset β => a ∉ L ∧ (∀ x, B.c x = b → MmsPins.strong B E a x →
      ∃ e ∈ L, MmsPins.strong B E e x)
  have get (L : Finset β) : ∃ x, ok L →
      B.c x ≠ b ∧ MmsPins.charged B E a (L.biUnion B.p) x := by
    by_cases h : ok L
    · obtain ⟨x,t⟩ := MmsPins.billExists (B:=B) (b:=b) (a:=a) size ds (bad a)
        (MmsPins.away h.1) (fun _ => MmsPins.cleanL) (by
          intro x r s
          obtain ⟨e,p,q⟩ := h.2 x r s
          exact ⟨e,fun _ t => Finset.mem_biUnion.mpr ⟨e,p,t⟩,q⟩)
      exact ⟨x,fun _ => t⟩
    exact ⟨y,fun v => (h v).elim⟩
  choose g t using get
  refine ⟨g,?_⟩
  intro L n h
  obtain ⟨u,v⟩ := t L ⟨n,h⟩
  refine ⟨u,MmsPins.weakBill ds (MmsPins.away n) MmsPins.cleanL v,?_⟩
  intro K m q d eq
  have w := (t K ⟨m,q⟩).2
  rw [← eq] at w
  exact MmsPins.singleBill ds n m d v w
