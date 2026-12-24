import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPinAssignment
import AFTD.Kb.GameTheoryEconomics.MmsPinPeel
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairContactReserve
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerMatching
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerCover
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal

/-!
# mms_private_clear_tests

Topic: fair_division   Node: 8234ffab332d

Provenance: original. Related work: Private label preselection with arbitrary contacts for OP-4106 IN-2718, motivated by arXiv:2612.31277 and arXiv:2502.05141. See state/campaigns/subadditive_half_mms/session8.md, Removing outside contacts. Sharpness example mms_private_fan_obstruction.

Fix four types ι, β, α and τ with decidable equality. The index types ι for fixed classes, β for alternatives and τ for tests are finite. Write k for the cardinality of ι. At the outset assume that τ has at least k+2 elements and β has at least k elements and is nonempty. Each fixed index x has finite sets C x and P x of goods of type α, a predicate W x on finite sets of goods, and a Boolean color c x. Each alternative e has finite sets p e and Q e of goods and a predicate Z e on finite sets of goods. Each W x satisfies mms_self_dual on C x. Each P x is contained in C x, wins for W x and is disjoint from every C y with y different from x. Different fixed classes of equal color are disjoint. The sets p e are pairwise disjoint for distinct e and each misses every P x and its own Q e. Each Q e is disjoint from every C x. Each Z e satisfies mms_self_dual on the union of p e and Q e, and wins on Q e. Then there exists a single e in β such that the following holds for every indexed family D from the already fixed type τ to finite sets of goods. Suppose D i and D j are disjoint for distinct indices. Suppose also that there exists a finite subset of τ of cardinality at least k on which each D i is disjoint from every p v for v in β. Then there exist an index j in τ and two families S and T of finite sets of goods indexed by Option ι. Each W x wins on both S (some x) and T (some x), and Z e wins on both S none and T none. Within each family the sets at distinct indices are disjoint. The intersection of D j with the union of all sets in S is disjoint from the union of all sets in T.
-/

set_option maxHeartbeats 2000000
namespace MmsPins
open Finset
open scoped Classical
noncomputable section
variable {ι β α τ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
variable [Fintype ι] [Fintype τ] {B : Board ι β α} {a e : β} {x r : ι}
variable {E : β → τ → Finset α} {i j : τ} {b : Bool} {M : Finset ι} {f : ι → β}

def active (B : Board ι β α) (E : β → τ → Finset α) (e : β) (x : ι) (H : Finset α) :=
  hot (B.W x) H (B.P x) (E e)

structure Region (B : Board ι β α) (E : β → τ → Finset α) (e : β)
    (S : Finset ι) (G : Finset α) (A : Bool → Finset α) : Prop where
  many : 2 ≤ S.card
  sub : G ⊆ B.p e
  out : ∀ x ∉ S, Disjoint (B.C x) G
  give : ∀ x ∈ S, active B E e x G
  arms : ∀ b, A b ⊆ B.p e
  cost : ∀ x ∉ S, ¬ active B E e x (A (B.c x))
  win : ∀ b, hot (B.Z e) (A b) (B.Q e) (E e)

lemma twoHot {U V : Finset α} (ds : Pairwise fun i j => Disjoint (E e i) (E e j))
    (p : U ⊆ B.p e) (q : V ⊆ B.p e)
    (h : hot (B.Z e) U (B.Q e) (E e)) (g : hot (B.Z e) V (B.Q e) (E e)) :
    ¬ Disjoint U V := by
  intro z
  obtain ⟨i,_,_,u,_⟩ := h
  obtain ⟨j,n,w⟩ := g.next i
  have d := ds n
  have r := B.pq e
  apply ((B.guest e).2 _).mp u
  apply (B.guest e).1 _ _ _ ((mms_self_dual_local (B.guest e) _).mpr w)
  simp only [disjoint_left,subset_iff,mem_inter,mem_sdiff,mem_union] at p q d r z ⊢
  grind

lemma shrink (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ¬ works B e (E e)) : ∃ S G A, Region B E e S G A := by
  have cold (x) : ¬ active B E e x ∅ := by
    rintro ⟨i,j,n,p,q⟩
    have d := ds e n
    apply ((B.dual x).2 _).mp p
    apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr q)
    simp only [empty_union,disjoint_left,subset_iff,mem_inter,mem_sdiff] at d ⊢
    grind
  obtain ⟨S,R,u,_,out,give⟩ := mms_pin_peel B.C (B.p e) (active B E e) cold
  let G := B.p e \ univ.biUnion R
  let K (b : Bool) := (univ.filter fun x => B.c x = b).biUnion R
  let A (b : Bool) := B.p e \ K (!b)
  have coldPart (b : Bool) (x) (p : B.c x = b) (z) (w : z ∈ B.C x)
      (m : z ∈ K b) : z ∈ R x := by
    obtain ⟨y,t,v⟩ := mem_biUnion.mp m
    have h : x = y := Classical.byContradiction fun n =>
      disjoint_left.mp (B.paint x y n (p.trans (mem_filter.mp t).2.symm)) w
        (mem_inter.mp ((u y).1 v)).1
    exact h.symm ▸ v
  have win (b) : hot (B.Z e) (A b) (B.Q e) (E e) := by
    have h := share size (ds e) bad (!b) (A b) (by
      intro x p q
      refine (u x).2 (project (B:=B) (E:=E) (a:=e) (x:=x) ?_ q)
      intro z w m
      obtain ⟨k,l⟩ := mem_sdiff.mp m
      exact coldPart _ _ p z w (Classical.byContradiction fun n => l (mem_sdiff.mpr ⟨k,n⟩)))
    rw [inter_eq_right.mpr (show A b ⊆ B.p e from sdiff_subset)] at h
    exact h
  have outside (x) (n : x ∉ S) : ¬ active B E e x (A (B.c x)) := by
    intro q
    refine (u x).2 (project (B:=B) (E:=E) (a:=e) (x:=x) ?_ q)
    intro z w m
    obtain ⟨k,l⟩ := mem_sdiff.mp m
    have v : z ∈ univ.biUnion R := Classical.byContradiction fun g =>
      disjoint_left.mp (out _ n) w (mem_sdiff.mpr ⟨k,g⟩)
    obtain ⟨y,_,t⟩ := mem_biUnion.mp v
    by_cases j : B.c y = B.c x
    · exact coldPart _ _ rfl z w (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,j⟩,t⟩)
    have eq : B.c y = !B.c x := (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ j
    exact (l (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,eq⟩,t⟩)).elim
  have bothSides (b : Bool) : ∃ x ∈ S, B.c x = b := by
    by_contra! no
    have h := share size (ds e) bad b (B.p e \ A b) (by
      intro x p q
      have n : x ∉ S := fun v => no x v p
      have t := outside x n
      rw [p] at t
      apply t
      rw [sdiff_sdiff_self_left,inter_eq_right.mpr (show A b ⊆ B.p e from sdiff_subset)] at q
      exact q)
    exact twoHot (B:=B) (E:=E) (e:=e) (ds e) sdiff_subset inter_subset_left (win b) h
      (sdiff_disjoint.symm.mono_right inter_subset_right)
  refine ⟨S,G,A,?_,sdiff_subset,out,?_,fun _ => sdiff_subset,outside,win⟩
  · obtain ⟨x,p,h⟩ := bothSides false
    obtain ⟨y,q,t⟩ := bothSides true
    exact one_lt_card.mpr ⟨x,p,y,q,by grind⟩
  intro x m
  exact project (B:=B) (E:=E) (a:=e) (x:=x) (fun _ _ t => (mem_inter.mp t).2) (give x m)


def refused (B : Board ι β α) (E : β → τ → Finset α) (a : β) (A : Bool → Finset α)
    (b : Bool) (x : ι) (i : τ) :=
  if B.c x = b then B.W x (A b ∪ (B.P x ∩ E a i)) else ¬ B.W x (B.C x \ E a i)

structure Plan (B : Board ι β α) (E : β → τ → Finset α) (a : β) (r : ι) (M : Finset ι)
    (f : ι → β) (G : β → Finset α) (A : Bool → Finset α) : Prop where
  nr : r ∉ M
  inj : Set.InjOn f (↑M)
  alt : ∀ x ∈ M, f x ≠ a
  sub : ∀ e, G e ⊆ B.p e
  arms : ∀ b, A b ⊆ B.p a
  out : ∀ x ∉ insert r M, ∀ y ∈ M, Disjoint (B.C x) (G (f y))

variable {A : Bool → Finset α} {G : β → Finset α} {S : Finset ι}

def can (B : Board ι β α) (E : β → τ → Finset α) (a : β)
    (r : ι) (M : Finset ι) (f : ι → β) (G : β → Finset α) (A : Bool → Finset α)
    (b : Bool) (i : τ) :=
  (∀ x ∉ insert r M, ¬ refused B E a A b x i) ∧
  (∀ x ∈ M, active B E (f x) x (G (f x) \ E a i)) ∧
  hot (B.Z a) (A (!b) \ E a i) (B.Q a) (E a)

lemma getTest {F : β → Finset ι} {T : Finset τ} {H : β → Bool → Finset α}
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (reg : ∀ e, Region B E e (F e) (G e) (H e))
    (sub : F a ⊆ insert r M) (take : ∀ x ∈ M, x ∈ F (f x))
    (count : Fintype.card ι ≤ T.card) (clean : ∀ i ∈ T, ∀ e, Disjoint (B.p e) (E a i))
    (b : Bool) (u : Finset τ) (card : u.card ≤ 1) :
    ∃ i ∉ u, can B E a r M f G (H a) b i := by
  let V := univ \ insert r M
  have once (x) (p : x ∈ V) (i j) (v : refused B E a (H a) b x i)
      (w : refused B E a (H a) b x j) : i = j := by
    by_cases h : B.c x = b
    · simp only [refused,if_pos h] at v w
      have t := (reg a).cost x (fun m => (mem_sdiff.mp p).2 (sub m))
      rw [h] at t
      exact Classical.byContradiction fun n => t ⟨i,j,n,v,w⟩
    simp only [refused,if_neg h] at v w
    exact uniqueLoss (B.dual x) (ds a) v w
  obtain ⟨R,m,t⟩ := leave V (refused B E a (H a) b) once
  have lt : (R ∪ u).card < T.card := by
    have v := card_union_le R u
    have w := (reg a).many.trans (card_le_card sub)
    have eq := card_le_univ (insert r M)
    rw [show V = univ \ insert r M from rfl,card_sdiff_of_subset (subset_univ _),card_univ] at m
    omega
  obtain ⟨i,k,n⟩ := not_subset.mp (show ¬ T ⊆ R ∪ u from fun s => lt.not_ge (card_le_card s))
  have g (e) (L) (l : L ⊆ B.p e) : L \ E a i = L :=
    sdiff_eq_self_of_disjoint ((clean i k e).mono_left l)
  refine ⟨i,fun p => n (mem_union_right _ p),?_,?_,?_⟩
  · exact fun x p => t _ (fun q => n (mem_union_left _ q)) _
      (mem_sdiff.mpr ⟨mem_univ x,p⟩)
  · intro x p
    rw [g _ _ (reg (f x)).sub]
    exact (reg (f x)).give x (take x p)
  rw [g _ _ ((reg a).arms _)]
  exact (reg a).win _

def keepSet (B : Board ι β α) (f : ι → β) (G : β → Finset α)
    (A : Bool → Finset α) (b : Bool) (I J : Finset α) (S : Finset ι) (x : ι) :=
  (B.C x \ (((S.biUnion (G ∘ f)) ∪ (if B.c x = b then A b else ∅)) \ J)) \ I

def feasible (B : Board ι β α) (r : ι) (M : Finset ι) (f : ι → β) (G : β → Finset α)
    (A : Bool → Finset α) (b : Bool) (I J : Finset α) (S : Finset ι) :=
  ∀ x ∈ insert r M, x ∉ S → B.W x (keepSet B f G A b I J S x)

lemma switchTrial (p : Plan B E a r M f G A) {I J : Finset α} (dis : Disjoint I J) :
    ∃ S : Finset ι, S ⊆ M ∧ (feasible B r M f G A false I J S ∨
      feasible B r M f G A true J I S) := by
  let H := M.powerset.filter (fun S => ∀ x ∈ M \ S, B.W x (keepSet B f G A false I J S x))
  have full : M ∈ H := by simp [H]; grind
  obtain ⟨S,u,m⟩ := exists_min_image H card ⟨_,full⟩
  obtain ⟨s,t⟩ := mem_filter.mp u
  have sub := mem_powerset.mp s
  by_cases h : feasible B r M f G A false I J S
  · exact ⟨S,sub,Or.inl h⟩
  refine ⟨M \ S,sdiff_subset,Or.inr ?_⟩
  intro x mem n
  have lose : ¬ B.W x (keepSet B f G A false I J S x) := by
    intro w
    by_cases a1 : x ∈ S
    · apply (card_lt_card (erase_ssubset a1)).not_ge
      apply m
      refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),?_⟩
      intro y hy
      have win : B.W y (keepSet B f G A false I J S y) := by
        by_cases z : y = x
        · exact z.symm ▸ w
        exact t y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
          fun v => (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨z,v⟩)⟩)
      apply (B.dual y).1 _ _ _ win
      exact sdiff_subset_sdiff (sdiff_subset_sdiff Subset.rfl
        (sdiff_subset_sdiff (union_subset_union
          (biUnion_subset_biUnion_of_subset_left _ (erase_subset x S)) Subset.rfl) Subset.rfl))
        Subset.rfl
    have eq : x = r := (mem_insert.mp mem).resolve_right fun g => n (mem_sdiff.mpr ⟨g,a1⟩)
    apply h
    intro y hy q
    by_cases e : y = x
    · exact e.symm ▸ w
    exact t y (mem_sdiff.mpr ⟨(mem_insert.mp hy).resolve_left (by grind),q⟩)
  have sep : Disjoint (S.biUnion (G ∘ f)) ((M \ S).biUnion (G ∘ f)) := by
    apply disjoint_left.mpr
    intro v u q
    obtain ⟨y,k,l⟩ := mem_biUnion.mp u
    obtain ⟨z,c,d⟩ := mem_biUnion.mp q
    obtain ⟨o,g⟩ := mem_sdiff.mp c
    have ne : f y ≠ f z := fun e => g ((p.inj (sub k) o e) ▸ k)
    exact disjoint_left.mp (B.sep ne) (p.sub _ l) (p.sub _ d)
  have free (T : Finset ι) (u : T ⊆ M) (b) : Disjoint (T.biUnion (G ∘ f)) (A b) := by
    apply disjoint_left.mpr
    intro z v q
    obtain ⟨y,k,l⟩ := mem_biUnion.mp v
    exact disjoint_left.mp (B.sep (p.alt _ (u k))) (p.sub _ l) (p.arms _ q)
  have left := free S sub true
  have right := free (M \ S) sdiff_subset false
  apply (B.dual x).1 _ _ _ (reduce (B.dual x) lose)
  cases e : B.c x <;>
    simp only [keepSet,e,subset_iff,disjoint_left,mem_sdiff,mem_union,notMem_empty,
      Bool.false_eq_true,Bool.true_eq_false,↓reduceIte] at dis sep left right ⊢ <;> grind

lemma twoSupplies {D : τ → Finset α} (sub : G e ⊆ B.p e) (color : Bool) {i j : τ} {E : τ → Finset α}
    (d : Pairwise fun i j => Disjoint (E i) (E j))
    (u : hot (B.W x) (G e \ D i) (B.P x) E)
    (v : hot (B.W x) (G e \ D j) (B.P x) E) :
    choices (B.W x) (B.C x ∩ (G e ∪ B.P x)) (B.C x ∩ ((G e \ D j) ∪ B.P x)) (D i) (color) := by
  obtain ⟨r,_,_,p,_⟩ := u
  obtain ⟨s,n,q⟩ := v.next r
  let A := B.C x ∩ ((G e \ D i) ∪ (B.P x ∩ E r))
  let H := B.C x ∩ ((G e \ D j) ∪ (B.P x ∩ E s))
  have a : B.W x A := (mms_self_dual_local (B.dual x) _).mpr p
  have b : B.W x H := (mms_self_dual_local (B.dual x) _).mpr q
  have k := d n
  have l := (B.stay e x).mono_left sub
  have sub : H ⊆ B.C x ∩ ((G e \ D j) ∪ B.P x) :=
    inter_subset_inter Subset.rfl (union_subset_union Subset.rfl inter_subset_left)
  have left : A ⊆ B.C x ∩ (G e ∪ B.P x) :=
    inter_subset_inter Subset.rfl (union_subset_union sdiff_subset inter_subset_left)
  have right : H ⊆ B.C x ∩ (G e ∪ B.P x) :=
    inter_subset_inter Subset.rfl (union_subset_union sdiff_subset inter_subset_left)
  refine ⟨fun b => if b = color then A else H,?_,?_,?_,?_,?_⟩
  · intro t
    dsimp only
    split <;> assumption
  · intro t
    dsimp only
    split <;> assumption
  · intro t m
    simp only [if_neg m]
    exact sub
  · dsimp only
    split
    · simp only [A,subset_iff,mem_inter,mem_union,mem_sdiff]
      grind
    exact inter_subset_left.trans sub
  cases h : color <;>
    simp only [A,H,disjoint_left,mem_inter,mem_union,mem_sdiff, Bool.false_eq_true,
      Bool.true_eq_false,↓reduceIte] at l k ⊢ <;> grind


def coreOut (B : Board ι β α) (r : ι) (M : Finset ι) (f : ι → β) (G : β → Finset α)
    (A : Bool → Finset α) (b : Bool) (J : Finset α) (S : Finset ι) (x : ι) :=
  if x ∈ S then B.C x ∩ (G (f x) ∪ B.P x) else
    if x ∈ insert r M then
      B.C x \ (((S.biUnion (G ∘ f)) ∪ (if B.c x = b then A b else ∅)) \ J)
    else if B.c x = b then B.C x \ A b else B.C x

def coreIn (B : Board ι β α) (f : ι → β) (G : β → Finset α)
    (J : Finset α) (S : Finset ι) (x : ι) :=
  if x ∈ S then B.C x ∩ ((G (f x) \ J) ∪ B.P x) else B.P x

lemma playTrial (p : Plan B E a r M f G A)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (ui : can B E a r M f G A b i) (uj : can B E a r M f G A (!b) j)
    (sub : S ⊆ M) (yes : feasible B r M f G A b (E a i) (E a j) S) :
    works B a (E a) := by
  let U := coreOut B r M f G A b (E a j) S
  let H := coreIn B f G (E a j) S
  let c := fun x => decide (B.c x = b)
  have out (x) : U x ⊆ B.C x := by
    unfold U coreOut
    split
    · exact inter_subset_left
    split
    · exact sdiff_subset
    split
    · exact sdiff_subset
    exact Subset.rfl
  have avail (x) : choices (B.W x) (U x) (H x) (E a i) (c x) := by
    by_cases s : x ∈ S
    · simp only [U,H,coreOut,coreIn,if_pos s]
      exact twoSupplies (B:=B) (G:=G) (x:=x) (e:=f x) (D:=E a)
        (i:=i) (j:=j) (p.sub _) (c x) (ds (f x)) (ui.2.1 x (sub s)) (uj.2.1 x (sub s))
    simp only [U,H,coreOut,coreIn,if_neg s]
    by_cases g : x ∈ insert r M
    · rw [if_pos g]
      refine plain _ (B.own x).2 ?_ (yes x g s)
      intro y d
      refine mem_sdiff.mpr ⟨(B.own x).1 d,fun l => ?_⟩
      rcases mem_union.mp (mem_sdiff.mp l).1 with h|h
      · obtain ⟨v,_,w⟩ := mem_biUnion.mp h
        exact disjoint_left.mp (B.stay (f v) x) (p.sub _ w) d
      split at h
      · exact disjoint_left.mp (B.stay a x) (p.arms _ h) d
      simp at h
    rw [if_neg g]
    have w := ui.1 x g
    by_cases h : B.c x = b
    · simp only [refused,if_pos h] at w ⊢
      have l := (B.stay a x).mono_left (p.arms b)
      have k := (B.own x).1
      refine single (B.own x).2 (reduce (B.dual x) w) ?_ ?_ ?_ (by simp [c,h])
      all_goals
        simp only [disjoint_left,subset_iff,mem_inter,mem_sdiff,mem_union] at l k ⊢
        grind
    simp only [refused,if_neg h,not_not] at w ⊢
    exact plain _ (B.own x).2 (B.own x).1 w
  let V := (A b \ E a j) ∪ B.Q a
  have ag : choices (B.Z a) V (B.Q a) (E a i) true := by
    have h := uj.2.2
    rw [Bool.not_not] at h
    obtain ⟨k,n,w⟩ := h.next i
    have d := ds a n
    have l := (B.pq a).mono_left (p.arms b)
    refine single (B.ready a) w subset_union_right ?_ ?_ (by simp)
    all_goals
      simp only [V,disjoint_left,subset_iff,mem_inter,mem_sdiff,mem_union] at d l ⊢
      grind
  refine finish B i U H c V true avail ag ?_ ?_ ?_ out ?_
  · intro x y n
    have v := (B.apart n).mono_right (out y)
    unfold H coreIn
    split
    · next s =>
      apply disjoint_left.mpr
      intro z w l
      have t := (mem_union.mp (mem_inter.mp w).2).resolve_right
        (fun q => disjoint_left.mp v q l)
      obtain ⟨k,g⟩ := mem_sdiff.mp t
      have o := out y l
      unfold U coreOut at l
      split at l
      · next t =>
        have eq : f x ≠ f y := fun d => n (p.inj (sub s) (sub t) d)
        rcases mem_union.mp (mem_inter.mp l).2 with q|q
        · exact disjoint_left.mp (B.sep eq) (p.sub _ k) (p.sub _ q)
        exact disjoint_left.mp (B.stay _ _) (p.sub _ k) q
      split at l
      · exact (mem_sdiff.mp l).2 (mem_sdiff.mpr ⟨mem_union_left _
          (mem_biUnion.mpr ⟨x,s,k⟩),g⟩)
      next no => exact disjoint_left.mp (p.out y no x (sub s)) o k
    exact v
  · intro x y n h
    have u : ∀ a b c : Bool, decide (a = c) = decide (b = c) → a = b := by decide
    exact (B.paint _ _ n (u _ _ _ h)).mono (out x) (out y)
  · intro x
    have m : V ⊆ B.p a ∪ B.Q a := union_subset_union (sdiff_subset.trans (p.arms _)) Subset.rfl
    apply Disjoint.mono_right m
    unfold H coreIn
    split
    · next s =>
      refine disjoint_union_right.mpr ⟨?_,(B.free a x).symm.mono_left inter_subset_left⟩
      exact (disjoint_union_left.mpr ⟨(B.sep (p.alt x (sub s))).mono_left
        (sdiff_subset.trans (p.sub _)),(B.stay a x).symm⟩).mono_left inter_subset_right
    exact disjoint_union_right.mpr
      ⟨(B.stay a x).symm,(B.free a x).symm.mono_left (B.own x).1⟩
  intro x t
  have z : B.c x = b := of_decide_eq_true t
  refine disjoint_union_right.mpr ⟨?_,(B.free a x).symm.mono_left (out x)⟩
  unfold U coreOut
  split
  · next s =>
    exact (disjoint_union_left.mpr ⟨(B.sep (p.alt _ (sub s))).mono_left (p.sub _),
      (B.stay a x).symm⟩).mono inter_subset_right (sdiff_subset.trans (p.arms _))
  split
  · simp only [if_pos z,disjoint_left,mem_sdiff,mem_union]
    grind
  exact sdiff_disjoint.mono_right sdiff_subset


lemma planClose (p : Plan B E a r M f G A)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (ne : i ≠ j)
    (ui : can B E a r M f G A false i) (uj : can B E a r M f G A true j) :
    works B a (E a) := by
  obtain ⟨S,sub,h⟩ := switchTrial p (ds a ne)
  rcases h with k|k
  · exact playTrial p ds ui uj sub k
  exact playTrial p ds uj ui sub k

lemma clearTests [Fintype β] (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (many : Fintype.card ι ≤ Fintype.card β) (pos : 0 < Fintype.card β)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (clean : ∀ e, ∃ T : Finset τ, Fintype.card ι ≤ T.card ∧
      ∀ i ∈ T, ∀ v, Disjoint (B.p v) (E e i))
    (bad : ∀ e, ¬ works B e (E e)) : False := by
  choose F G H reg using fun e => shrink size ds (bad e)
  obtain ⟨a,r,M,f,n,u,h,t⟩ := mms_pin_assignment F
    (fun e => card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (reg e).many)) pos many
  have p : Plan B E a r M f G (H a) :=
    ⟨n,h,fun x m => (t x m).1,fun e => (reg e).sub,(reg a).arms,fun x w y q =>
      (reg (f y)).out x (fun s => w ((t y q).2.2 s))⟩
  obtain ⟨T,c,g⟩ := clean a
  have select := getTest (f:=f) ds reg u (fun x m => (t x m).2.1) c g
  obtain ⟨i,_,v⟩ := select false ∅ (by simp)
  obtain ⟨j,d,w⟩ := select true {i} (by simp)
  exact bad a (planClose p ds (by simpa [ne_comm] using d) v w)

end
end MmsPins

theorem mms_private_clear_tests {ι β α τ : Type}
    [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
    [Fintype ι] [Fintype β] [Fintype τ]
    (C P : ι → Finset α) (W : ι → Finset α → Prop) (c : ι → Bool)
    (p : β → Finset α) (Q : β → Finset α) (Z : β → Finset α → Prop) :
    Fintype.card ι + 2 ≤ Fintype.card τ →
    Fintype.card ι ≤ Fintype.card β → 0 < Fintype.card β →
    (∀ x, mms_self_dual (C x) (W x)) →
    (∀ x, P x ⊆ C x ∧ W x (P x)) →
    (Pairwise fun x y => Disjoint (P x) (C y)) →
    (∀ x y, x ≠ y → c x = c y → Disjoint (C x) (C y)) →
    (Pairwise fun e f => Disjoint (p e) (p f)) →
    (∀ e x, Disjoint (p e) (P x)) → (∀ e, Disjoint (p e) (Q e)) →
    (∀ e x, Disjoint (Q e) (C x)) →
    (∀ e, mms_self_dual (p e ∪ Q e) (Z e)) → (∀ e, Z e (Q e)) →
    ∃ e, ∀ D : τ → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) →
      (∃ T : Finset τ, Fintype.card ι ≤ T.card ∧ ∀ i ∈ T, ∀ v, Disjoint (p v) (D i)) →
      ∃ (j : τ) (S T : Option ι → Finset α),
        (∀ x, W x (S (some x)) ∧ W x (T (some x))) ∧ Z e (S none) ∧ Z e (T none) ∧
        (Pairwise fun x y => Disjoint (S x) (S y)) ∧
        (Pairwise fun x y => Disjoint (T x) (T y)) ∧
        Disjoint ((Finset.univ.biUnion S) ∩ D j) (Finset.univ.biUnion T) := by
  classical
  intro size many pos dual own apart paint sep stay pq free guest ready
  let B : MmsPins.Board ι β α :=
    ⟨C,P,W,c,p,fun _ => ∅,Q,Z,dual,own,apart,paint,sep,stay,pq,free,guest,ready⟩
  by_contra h
  have get (e) : ∃ D : τ → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) ∧
      (∃ T : Finset τ, Fintype.card ι ≤ T.card ∧ ∀ i ∈ T, ∀ v, Disjoint (p v) (D i)) ∧
      ¬ MmsPins.works B e D := by
    by_contra no
    exact h ⟨e,fun D d t => Classical.byContradiction fun w => no ⟨D,d,t,w⟩⟩
  choose E d t bad using get
  exact MmsPins.clearTests (B:=B) size many pos d t bad
