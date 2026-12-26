import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairContactReserve
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerMatching
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerCover
import AFTD.Kb.GameTheoryEconomics.MmsPrivateSaturatedStar
import AFTD.Kb.GameTheoryEconomics.MmsPrivateClearTests
import AFTD.Kb.GameTheoryEconomics.MmsPrivateCriticalTests

/-!
# mms_private_internal_grants

Topic: fair_division   Node: 5d996f10826b

Provenance: helper lemma. Helper for the private advance choice problem mms_private_many_contact_reserve, OP-4106 IN-2739. See state/campaigns/subadditive_half_mms/session10.md.

Fix types of fixed players, labels, goods and tests, all with decidable equality. The players, labels and tests are finite and there are at least two more tests than players. Each player x has a finite class C x, a monotone self-dual rule W x on it, and a winning subset P x missing every other class. Players have Boolean colors and classes within each color are pairwise disjoint. A label e has an extra part p e and a disjoint private part Q e, both finite, and a monotone self-dual rule Z e on their union winning on Q e. Each Q e misses every fixed class. Extra parts are pairwise disjoint and avoid all P x. For each e fix a row E e of pairwise disjoint finite tests that blocks e. This means no test in the row has two allocations, each consisting of pairwise disjoint wins for the players and e, whose occupied unions have disjoint traces on that test. A set H is active at x for e if adding P x restricted to either of two distinct tests of E e gives x a win. Write F e x for strength, meaning every cut of p e into two complementary pieces has an active side. Fix a guest label a and an inside set consisting of a player r and a set M not containing r, containing all players strong at a. Assign distinct labels f x other than a to the players x of M. Choose a subset G h of each extra part p h. Require every assigned subset G (f x) to be active for x at f x and to miss all classes outside the inside set. Some x in M and two distinct tests of a make the entire part p (f x) inactive at x for label f x after removal of either individual test.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 2400
namespace MmsRelay
open MmsPins Finset
open scoped Classical
noncomputable section
variable {ι β α τ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
variable [Fintype ι] [Fintype τ] {B : Board ι β α} {a e : β} {x y r : ι}
variable {E : β → τ → Finset α} {i j : τ} {b d : Bool} {M S : Finset ι} {f : ι → β}
variable {A : Bool → Finset α} {G : β → Finset α} {H K I J : Finset α}

lemma columnOrRow (R : τ → τ → Prop)
    (pair : ∀ i j k l, R i j → R k l → i ≠ k → j ≠ l → False) :
    (∃ i, ∀ k l, R k l → k = i) ∨ (∃ j, ∀ k l, R k l → l = j) ∨ ∀ k l, ¬ R k l := by
  by_cases z : ∃ i j, R i j
  · obtain ⟨i,j,u⟩ := z
    by_cases h : ∀ k l, R k l → k = i
    · exact Or.inl ⟨i,h⟩
    obtain ⟨k,t⟩ := not_forall.mp h
    obtain ⟨l,n⟩ := not_forall.mp t
    obtain ⟨v,m⟩ := Classical.not_imp.mp n
    have jl : l = j := Classical.byContradiction (pair k l i j v u m)
    subst l
    exact Or.inr (Or.inl ⟨j,fun p q w => Classical.byContradiction fun nq =>
      if e : p = i then pair p q k j w v (fun t => m (t.symm.trans e)) nq else pair p q i j w u e nq⟩)
  exact Or.inr (Or.inr fun k l w => z ⟨k,l,w⟩)

lemma findPair (P Q : τ → Prop) (R S : τ → τ → Prop)
    (avail : ∀ U : Finset τ, U.card ≤ 2 → ∃ i ∉ U, P i)
    (more : ∀ U : Finset τ, U.card ≤ 2 → ∃ i ∉ U, Q i)
    (pair : ∀ i j k l, R i j → R k l → i ≠ k → j ≠ l → False)
    (pair' : ∀ i j k l, S i j → S k l → i ≠ k → j ≠ l → False) :
    ∃ i j, i ≠ j ∧ P i ∧ Q j ∧ ¬ R i j ∧ ¬ S i j := by
  obtain ⟨d,_,_⟩ := avail ∅ (by simp)
  have marks (D : τ → τ → Prop)
      (ok : ∀ i j k l, D i j → D k l → i ≠ k → j ≠ l → False) :
      (∃ i, ∀ k l, D k l → k = i) ∨ (∃ j, ∀ k l, D k l → l = j) := by
    rcases columnOrRow D ok with h|h|h
    · exact .inl h
    · exact .inr h
    exact .inl ⟨d,fun k l w => (h k l w).elim⟩
  have two (p q : τ) : ({p,q} : Finset τ).card ≤ 2 := by
    simpa using card_insert_le p ({q} : Finset τ)
  rcases marks R pair with ⟨p,w⟩|⟨p,w⟩ <;> rcases marks S pair' with ⟨q,v⟩|⟨q,v⟩
  · obtain ⟨i,a,h⟩ := avail _ (two p q)
    obtain ⟨j,c,u⟩ := more {i} (by simp)
    simp only [mem_insert,mem_singleton,not_or] at a c
    exact ⟨i,j,Ne.symm c,h,u,fun z => a.1 (w _ _ z),fun z => a.2 (v _ _ z)⟩
  · obtain ⟨i,a,h⟩ := avail {p} (by simp)
    obtain ⟨j,c,u⟩ := more _ (two i q)
    simp only [mem_insert,mem_singleton,not_or] at a c
    exact ⟨i,j,Ne.symm c.1,h,u,fun z => a (w _ _ z),fun z => c.2 (v _ _ z)⟩
  · obtain ⟨i,a,h⟩ := avail {q} (by simp)
    obtain ⟨j,c,u⟩ := more _ (two i p)
    simp only [mem_insert,mem_singleton,not_or] at a c
    exact ⟨i,j,Ne.symm c.1,h,u,fun z => c.2 (w _ _ z),fun z => a (v _ _ z)⟩
  obtain ⟨j,c,u⟩ := more _ (two p q)
  obtain ⟨i,a,h⟩ := avail {j} (by simp)
  simp only [mem_insert,mem_singleton,not_or] at a c
  exact ⟨i,j,a,h,u,fun z => c.1 (w _ _ z),fun z => c.2 (v _ _ z)⟩

-- Split each exterior class at a into two inactive pieces. Either piece
-- may be surrendered on the guest's side, while the inside part is free.
def inner (B : Board ι β α) (r : ι) (M : Finset ι) (b : Bool) :=
  ((insert r M).filter fun x => B.c x = b).biUnion B.C

structure Halves (B : Board ι β α) (E : β → τ → Finset α) (a : β)
    (r : ι) (M : Finset ι) (A : Bool → Bool → Finset α) : Prop where
  sub : ∀ t b, A t b ⊆ B.p a
  all : ∀ b, B.p a ⊆ A false b ∪ A true b
  both : ∀ t b, B.p a ∩ inner B r M b ⊆ A t b
  tiny : ∀ t x, x ∉ insert r M → ¬ active B E a x (A t (B.c x))
  apart : ∀ x, x ∉ insert r M → Disjoint (B.C x ∩ A false (B.c x)) (A true (B.c x))

lemma halvesExist
    (core : ∀ x, strong B E a x → x ∈ insert r M) :
    ∃ A, Halves B E a r M A := by
  have get (x) : ∃ D, x ∉ insert r M →
      ¬ active B E a x (B.p a ∩ D) ∧ ¬ active B E a x (B.p a \ D) := by
    by_cases m : x ∈ insert r M
    · exact ⟨∅,fun n => (n m).elim⟩
    obtain ⟨D,u⟩ := not_forall.mp (show ¬ strong B E a x from fun s => m (core x s))
    exact ⟨D,fun _ => not_or.mp u⟩
  choose D tiny using get
  let V b := (univ \ insert r M).filter fun y => B.c y = b
  let U b := (V b).biUnion (fun y => B.C y ∩ D y)
  let A (t b : Bool) := if t then B.p a \ U b else B.p a ∩ U b
  have mem (x) (m : x ∉ insert r M) (z) (p : z ∈ B.C x) : z ∈ U (B.c x) ↔ z ∈ D x := by
    constructor
    · intro q
      obtain ⟨y,k,v⟩ := mem_biUnion.mp q
      obtain ⟨h,l⟩ := mem_inter.mp v
      have eq : y = x := Classical.byContradiction fun n =>
        disjoint_left.mp (B.paint y x n (mem_filter.mp k).2) h p
      exact eq ▸ l
    exact fun h => mem_biUnion.mpr ⟨x,mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,m⟩,rfl⟩,mem_inter.mpr ⟨p,h⟩⟩
  -- All goods not on an exterior class of this color can be used on both sides.
  let H := fun t b => A t b ∪ (B.p a ∩ inner B r M b)
  have localPart (t x) (m : x ∉ insert r M) (z) (p : z ∈ B.C x) (q : z ∈ H t (B.c x)) :
      z ∈ A t (B.c x) := by
    rcases mem_union.mp q with h|h
    · exact h
    obtain ⟨y,k,u⟩ := mem_biUnion.mp (mem_inter.mp h).2
    have n : y ≠ x := fun l => m (l ▸ (mem_filter.mp k).1)
    exact (disjoint_left.mp (B.paint y x n (mem_filter.mp k).2) u p).elim
  refine ⟨H,fun t b => union_subset ?_ inter_subset_left,?_,fun _ _ => subset_union_right,?_,?_⟩
  · unfold A
    split
    · exact sdiff_subset
    exact inter_subset_left
  · intro b z l
    by_cases q : z ∈ U b
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨l,q⟩))
    exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨l,q⟩))
  · intro t x m k
    cases t
    · apply (tiny x m).1
      refine project (B:=B) (E:=E) (a:=a) (x:=x) ?_ k
      intro z p q
      obtain ⟨u,v⟩ := mem_inter.mp (localPart false x m z p q)
      exact mem_inter.mpr ⟨u,(mem x m z p).mp v⟩
    apply (tiny x m).2
    refine project (B:=B) (E:=E) (a:=a) (x:=x) ?_ k
    intro z p q
    obtain ⟨u,v⟩ := mem_sdiff.mp (localPart true x m z p q)
    exact mem_sdiff.mpr ⟨u,fun k => v ((mem x m z p).mpr k)⟩
  intro x m
  refine disjoint_left.mpr ?_
  intro z v h
  obtain ⟨p,q⟩ := mem_inter.mp v
  exact (mem_sdiff.mp (localPart true x m z p h)).2
    (mem_inter.mp (localPart false x m z p q)).2

variable {U : Bool → Bool → Finset α}
def restrictArm (B : Board ι β α) (E : β → τ → Finset α) (a : β) (r : ι)
    (M : Finset ι) (U : Bool → Bool → Finset α) (b t : Bool) (j : τ) :=
  U t b \ (inner B r M b ∩ E a j)

def struck (B : Board ι β α) (E : β → τ → Finset α) (a : β) (r : ι)
    (M : Finset ι) (U : Bool → Bool → Finset α) (b : Bool) (i j : τ) :=
  ¬ ∃ t, B.Z a (restrictArm B E a r M U b t j ∪ (B.Q a \ E a i))

lemma uniqueStrike (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (u : Halves B E a r M U) (b : Bool) (i j k l)
    (w : struck B E a r M U b i j) (v : struck B E a r M U b k l)
    (n : i ≠ k) (m : j ≠ l) : False := by
  have large : B.p a ∪ B.Q a ⊆
      (restrictArm B E a r M U b false j ∪ (B.Q a \ E a i)) ∪
      (restrictArm B E a r M U b true l ∪ (B.Q a \ E a k)) := by
    intro z p
    rcases mem_union.mp p with q|q
    · have g := u.all b q
      by_cases h : z ∈ inner B r M b
      · have f := u.both false b (mem_inter.mpr ⟨q,h⟩)
        have t := u.both true b (mem_inter.mpr ⟨q,h⟩)
        have d := ds a m
        simp only [restrictArm,mem_union,mem_sdiff,mem_inter,disjoint_left] at d ⊢
        grind
      simp only [restrictArm,mem_union,mem_sdiff,mem_inter] at g ⊢
      grind
    have d := ds a n
    simp only [mem_union,mem_sdiff,disjoint_left] at d ⊢
    grind
  apply v
  refine ⟨true,(B.guest a).1 _ _ ?_ (reduce (B.guest a)
    (show ¬ B.Z a (restrictArm B E a r M U b false j ∪ (B.Q a \ E a i)) from
      fun win => w ⟨false,win⟩))⟩
  exact fun z h => (mem_union.mp (large (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2

lemma restrictAway {t : Bool} {z : ι} (h : z ∈ insert r M) (c : B.c z = b) :
    Disjoint (B.C z ∩ restrictArm B E a r M U b t j) (E a j) := by
  refine disjoint_left.mpr ?_
  intro l p q
  obtain ⟨v,w⟩ := mem_inter.mp p
  exact (mem_sdiff.mp w).2 (mem_inter.mpr
    ⟨mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨h,c⟩,v⟩,q⟩)

lemma readyBoth (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (n : r ∉ M) (u : Halves B E a r M U)
    (k : (lost B E a M f G).card ≤ M.card)
    (b : Bool) (Y : Finset τ) (low : Y.card ≤ 2) :
    ∃ i ∉ Y, ∀ t, Ready B E a r M f G (U t) b i := by
  let V := univ \ insert r M
  let fail (x : ι) (i : τ) := ∃ t, refused B E a (U t) b x i
  have once (x) (m : x ∈ V) (i j) (v : fail x i) (w : fail x j) : i = j := by
    obtain ⟨s,h⟩ := v
    obtain ⟨t,l⟩ := w
    by_cases c : B.c x = b
    · simp only [refused,if_pos c] at h l
      by_contra ij
      by_cases e : s = t
      · subst s
        have z := u.tiny t x (mem_sdiff.mp m).2
        rw [c] at z
        exact z ⟨i,j,ij,h,l⟩
      have d : Disjoint (B.C x ∩ U s b) (U t b) := by
        have v := u.apart x (mem_sdiff.mp m).2
        rw [c] at v
        cases s <;> cases t <;> simp only [disjoint_left,mem_inter] at v ⊢ <;> grind
      have z := ds a ij
      have p := B.stay a x
      have rs := u.sub s b
      have rt := u.sub t b
      apply ((B.dual x).2 _).mp h
      apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr l)
      simp only [subset_iff,disjoint_left,mem_inter,mem_union,mem_sdiff] at d z p rs rt ⊢
      grind
    simp only [refused,if_neg c] at h l
    exact uniqueLoss (B.dual x) (ds a) h l
  obtain ⟨X,cost,free⟩ := leave V fail once
  have lt : (X ∪ lost B E a M f G ∪ Y).card < (univ : Finset τ).card := by
    have z := card_union_le X (lost B E a M f G)
    have q := card_union_le (X ∪ lost B E a M f G) Y
    have y := card_le_univ (insert r M)
    rw [card_insert_of_notMem n] at y
    rw [show V = univ \ insert r M from rfl,card_sdiff_of_subset (subset_univ _),card_univ,
      card_insert_of_notMem n] at cost
    rw [card_univ]
    omega
  obtain ⟨i,_,t⟩ := not_subset.mp (show ¬ univ ⊆ X ∪ lost B E a M f G ∪ Y from
    fun h => lt.not_ge (card_le_card h))
  simp only [mem_union,not_or] at t
  refine ⟨i,t.2,fun s => ⟨fun x m v => free i t.1.1 _ (mem_sdiff.mpr ⟨mem_univ _,m⟩) ⟨s,v⟩,?_⟩⟩
  exact fun x m => Classical.byContradiction fun v => t.1.2 (mem_filter.mpr ⟨mem_univ _,x,m,v⟩)

lemma insideLoss (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ¬ works B a (E a)) (n : r ∉ M)
    (inj : Set.InjOn f (↑M)) (dif : ∀ x ∈ M, f x ≠ a)
    (core : ∀ x, strong B E a x → x ∈ insert r M)
    (sub : ∀ e, G e ⊆ B.p e)
    (outside : ∀ x ∉ insert r M, ∀ y ∈ M, Disjoint (B.C x) (G (f y)))
    (base : ∀ x ∈ M, active B E (f x) x (G (f x))) :
    M.card < (lost B E a M f G).card := by
  obtain ⟨U,u⟩ := halvesExist core
  have p (t) : Plan B E a r M f G (U t) := ⟨n,inj,dif,sub,u.sub t,outside⟩
  by_contra! cost
  let P (b : Bool) (i : τ) := ∀ t, Ready B E a r M f G (U t) b i
  obtain ⟨i,j,ij,first,second,win,other⟩ := findPair (P false) (P true)
    (struck B E a r M U false) (fun i j => struck B E a r M U true j i)
    (readyBoth size ds n u cost false) (readyBoth size ds n u cost true)
    (uniqueStrike ds u false) (fun i j k l w v n m => uniqueStrike ds u true j i l k w v m n)
  unfold struck at win other
  obtain ⟨s,l⟩ := not_not.mp win
  obtain ⟨t,q⟩ := not_not.mp other
  have fit : Fit B r M false true (restrictArm B E a r M U false s j)
      (restrictArm B E a r M U true t i) (E a i) (E a j) :=
    ⟨ds a ij,fun _ _ h k => absurd (h.symm.trans k) (by decide),
      fun _ h c => restrictAway h c,fun _ h c => restrictAway h c⟩
  obtain ⟨S,h,w⟩ := swap (p s) (sdiff_subset.trans (u.sub s false))
    (sdiff_subset.trans (u.sub t true)) fit
  apply bad
  rcases w with v|v
  · exact run (p s) ds base h (first s) sdiff_subset l v
  exact run (p t) ds base h (second t) sdiff_subset q v

end
end MmsRelay

theorem mms_private_internal_grants {ι β α τ : Type}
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
    ∀ (a : β) (r : ι) (M : Finset ι) (f : ι → β) (G : β → Finset α),
      r ∉ M → Set.InjOn f (↑M) → (∀ x ∈ M, f x ≠ a) →
      (∀ x, F a x → x ∈ insert r M) → (∀ h, G h ⊆ p h) →
      (∀ x ∉ insert r M, ∀ y ∈ M, Disjoint (C x) (G (f y))) →
      (∀ x ∈ M, active (f x) x (G (f x))) →
      ∃ x ∈ M, ∃ i j, i ≠ j ∧ ¬ active (f x) x (p (f x) \ E a i) ∧
        ¬ active (f x) x (p (f x) \ E a j) := by
  intro size dual own apart paint sep stay pq free guest ready ds bad
  let B : MmsPins.Board ι β α :=
    ⟨C,P,W,c,p,fun _ => ∅,Q,Z,dual,own,apart,paint,sep,stay,pq,free,guest,ready⟩
  dsimp only
  intro a r M f G n inj dif core sub outside base
  exact MmsRelay.damage (B:=B) (a:=a) (M:=M) (f:=f) (G:=G) ds base
    (MmsRelay.insideLoss (B:=B) size ds (bad a) n inj dif core sub outside base)
