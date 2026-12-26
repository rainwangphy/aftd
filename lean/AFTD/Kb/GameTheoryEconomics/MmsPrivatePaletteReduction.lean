import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairContactReserve
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerMatching
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerCover
import AFTD.Kb.GameTheoryEconomics.MmsPrivateSaturatedStar
import AFTD.Kb.GameTheoryEconomics.MmsPrivateCoordinatedCuts
import AFTD.Kb.GameTheoryEconomics.MmsPrivateParallelGrants
import AFTD.Kb.GameTheoryEconomics.MmsSingleDeletionOrientation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_private_palette_reduction

Topic: fair_division   Node: dae6ae74e2c5

Provenance: helper lemma. OP-4106, IN-2739. Alternating picks as in arXiv:2506.21493 Theorem 13 and Corollary 14, adapted to contact grants. See state/campaigns/subadditive_half_mms/picking.md. See also twohits.md for the definition of working anchors and the parallel grants argument.

Fix types ι, β, α, τ with decidable equality. The types ι, β, τ are finite. Set k = card ι. Assume k+2 ≤ card τ. Also assume the following selection principle holds for the given player and label types and coloring for all S and L as specified. Given a finite player type and a finite label type with decidable equality and Boolean player colors c, let k be the number of players. Each player x has a set S x of labels. Let L assign to every player y, player set M and label set R a subset of R, increasing under enlarging M and R. Seek a set M of true-color players, a set R of labels, a label a in R, a natural number q at least two and a player set V. Every true-color player with a in S x must be in M. Each x in M must have at least q labels of S x in R other than a. V must contain every false-color player y for whom a belongs to L y M R and L y M applied to the complement of R has at most k elements. Require |V|+2 ≤ q. The fixed players x of type ι have finite sets C x and P x of goods of type α, predicates W x on finite sets, and Boolean colors c x. Each alternative e of type β has finite sets p e and Q e of goods and a predicate Z e on finite sets. For every x assume mms_self_dual (C x) (W x), P x ⊆ C x and W x (P x). For all distinct x,y assume P x disjoint from C y, and if c x = c y also assume C x disjoint from C y. The p e are pairwise disjoint for distinct e. Each p e is disjoint from all P x and from Q e. Each Q e is disjoint from all C x. For each e assume mms_self_dual (p e ∪ Q e) (Z e) and Z e (Q e). Then there exists one e in β such that for every D : τ → Finset α pairwise disjoint at distinct indices there exist an index j of type τ and two families S,T of finite sets indexed by Option ι such that each W x wins on both S (some x) and T (some x), Z e wins on S none and T none, within each family sets at distinct indices are disjoint, and the intersection of the union of S with D j is disjoint from the union of T. The type τ is fixed before selecting e.
-/

namespace MmsPicking
open Finset
variable {α ι : Type} [DecidableEq α] [DecidableEq ι] [Fintype ι]

lemma coordinate (C : ι → Finset α) (W : ι → Finset α → Prop) (c : ι → Bool)
    (V : Finset ι) (paint : ∀ i j, i ≠ j → c i = c j → Disjoint (C i) (C j))
    (m : ∀ i, Monotone (W i)) (shade : ∀ i ∈ V, c i = false)
    (startB : ∀ i, c i = false → play (C i) (W i) true)
    (waitB : ∀ i, c i = false → i ∉ V → play (C i) (W i) false)
    (waitR : ∀ i, c i = true → ∀ H : Finset α, H.card ≤ V.card → play (C i \ H) (W i) false) :
    ∃ A : ι → Finset α, (∀ i, A i ⊆ C i ∧ W i (A i)) ∧ Pairwise fun i j => Disjoint (A i) (A j) := by
  have gift (i : ι) : ∃ Z : Finset α, Z ⊆ C i ∧ Z.card ≤ 1 ∧ (i ∉ V → Z = ∅) ∧
      (c i = false → play (C i \ Z) (fun S => W i (Z ∪ S)) false) := by
    by_cases n : i ∈ V
    · have w := startB i (shade i n)
      by_cases h : (C i).Nonempty
      · obtain ⟨g,t,p⟩ := (first h).mp w
        exact ⟨{g},singleton_subset_iff.mpr t,by simp,fun k => (k n).elim,
          fun _ => by simpa only [sdiff_singleton_eq_erase,singleton_union] using p⟩
      exact ⟨∅,empty_subset _,by simp,fun _ => rfl,fun _ => by
        simpa only [sdiff_empty,empty_union] using
          ((finish h false).mpr ((finish h _).mp w))⟩
    exact ⟨∅,empty_subset _,by simp,fun _ => rfl,fun u => by
      simpa only [sdiff_empty,empty_union] using waitB i u n⟩
  choose Z hZ using gift
  let H := V.biUnion Z
  have small : H.card ≤ V.card := by
    calc
      H.card ≤ ∑ i ∈ V, (Z i).card := card_biUnion_le
      _ ≤ ∑ _ ∈ V, 1 := sum_le_sum fun i _ => (hZ i).2.1
      _ = V.card := by simp
  have own (i : ι) : Z i ⊆ H := by
    by_cases e : i ∈ V
    · exact subset_biUnion_of_mem Z e
    rw [(hZ i).2.2.1 e]
    exact empty_subset _
  have clear (i : ι) (p : c i = true) : Z i = ∅ :=
    (hZ i).2.2.1 (fun v => by have r := shade i v; simp [r] at p)
  let D (i : ι) := C i \ H
  let F (i : ι) := fun S => W i (Z i ∪ S)
  have ok (i : ι) : play (D i) (F i) false := by
    cases t : c i
    · have eq : D i = C i \ Z i := by
        apply Subset.antisymm (sdiff_subset_sdiff Subset.rfl (own i))
        intro z l
        obtain ⟨r,u⟩ := mem_sdiff.mp l
        apply mem_sdiff.mpr
        refine ⟨r,?_⟩
        intro a
        obtain ⟨j,n,b⟩ := mem_biUnion.mp a
        by_cases k : i = j
        · subst j
          exact u b
        exact disjoint_left.mp (paint _ _ k (t.trans (shade _ n).symm)) r ((hZ j).1 b)
      rw [eq]
      exact (hZ i).2.2.2 t
    simpa only [D,F,clear i t,empty_union] using waitR i t H small
  have sp : sparse D := by
    intro g i j k a b u l n
    have diff {v w : ι} (h : v ≠ w) (p : g ∈ D v) (s : g ∈ D w) : c v ≠ c w :=
      fun e => disjoint_left.mp (paint _ _ h e) (mem_sdiff.mp p).1 (mem_sdiff.mp s).1
    by_contra ne
    exact (show ∀ x y z : Bool, x ≠ y → x ≠ z → y ≠ z → False by decide) _ _ _
      (diff l a b) (diff n a u) (diff ne b u)
  obtain ⟨A,valid,dis⟩ := allocate (univ.biUnion D) D F
    (fun i => subset_biUnion_of_mem _ (mem_univ i))
    (fun i _ _ t => m i (union_subset_union Subset.rfl t)) sp
    (fun i b => (b (ok i)).elim)
  refine ⟨fun i => Z i ∪ A i,fun i =>
    ⟨union_subset (hZ i).1 ((valid i).1.trans sdiff_subset),(valid i).2⟩,?_⟩
  have apart (i j : ι) : Disjoint (A i) (Z j) :=
    (sdiff_disjoint.mono (valid i).1 (own j))
  intro i j n
  have zz : Disjoint (Z i) (Z j) := by
    by_cases e : i ∈ V
    · by_cases t : j ∈ V
      · exact (paint _ _ n ((shade i e).trans (shade j t).symm)).mono (hZ i).1 (hZ j).1
      simp [(hZ j).2.2.1 t]
    simp [(hZ i).2.2.1 e]
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨zz,(apart j i).symm⟩,
    disjoint_union_right.mpr ⟨apart i j,dis n⟩⟩

end MmsPicking

set_option maxHeartbeats 2000000
set_option maxRecDepth 2400
namespace MmsTwice
open MmsParallel MmsPins Finset
open scoped Classical
noncomputable section
variable {ι β α τ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
variable [Fintype ι] [Fintype τ] [Fintype β]
variable {B : Board ι β α} {a e : β} {x y : ι} {E : β → τ → Finset α}
variable {M N V : Finset ι} {R S : Finset β} {q : ℕ} {i j : τ} {D : Finset α}

def localPair (B : Board ι β α) (y : ι) (Z D : Finset α) :=
  ∃ U T, U ⊆ B.C y ∩ (B.P y ∪ Z) ∧ T ⊆ B.C y ∩ (B.P y ∪ Z) ∧
    B.W y U ∧ B.W y T ∧ Disjoint (U ∩ D) T

def zone (B : Board ι β α) (M : Finset ι) (R : Finset β) (a : β) :=
  B.p a ∪ (M.biUnion B.C ∩ R.biUnion B.p)

def anchors (B : Board ι β α) (y : ι) (M : Finset ι) (R : Finset β) :=
  R.filter fun a => ∀ I J, Disjoint I J →
    localPair B y (zone B M R a) I ∨ localPair B y (zone B M R a) J

lemma monoAnchor (B : Board ι β α) (y : ι) (m : M ⊆ N) (r : R ⊆ S) :
    anchors B y M R ⊆ anchors B y N S := by
  intro a k
  obtain ⟨v,p⟩ := mem_filter.mp k
  have l : zone B M R a ⊆ zone B N S a := union_subset_union Subset.rfl
    (inter_subset_inter (biUnion_subset_biUnion_of_subset_left B.C m) (biUnion_subset_biUnion_of_subset_left B.p r))
  have h (D : Finset α) (n : localPair B y (zone B M R a) D) :
      localPair B y (zone B N S a) D := by
    obtain ⟨u,t,c,d,z⟩ := n
    have s := inter_subset_inter (Subset.rfl : B.C y ⊆ B.C y)
      (union_subset_union (Subset.rfl : B.P y ⊆ B.P y) l)
    exact ⟨u,t,c.trans s,d.trans s,z⟩
  exact mem_filter.mpr ⟨r v, fun I J d => (p I J d).imp (h I) (h J)⟩

def ordinarySide (B : Board ι β α) (N : Finset ι) :=
  univ.filter fun y => B.c y = false ∧ y ∉ N

structure Red (B : Board ι β α) (E : β → τ → Finset α) (a : β)
    (M : Finset ι) (R : Finset β) (D : Finset α)
    (f : ι → Fin q → β) (A : ι → Fin q → Finset α) : Prop where
  paint : ∀ x ∈ M, B.c x = true
  deg : ∀ x ∈ M, Function.Injective (f x)
  mem : ∀ x ∈ M, ∀ t, f x t ∈ R ∧ f x t ≠ a ∧ strong B E (f x t) x
  sub : ∀ x ∈ M, ∀ t, A x t ⊆ B.C x ∩ B.p (f x t)
  act : ∀ x ∈ M, ∀ t, hot (B.W x) (A x t) (B.P x) (E (f x t))
  side : ∀ x ∈ M, ∀ t, A x t ⊆ D ∨ Disjoint (A x t) D

variable {f : ι → Fin q → β} {A : ι → Fin q → Finset α} {u v : ι → Fin q}

def taken (M : Finset ι) (A : ι → Fin q → Finset α) (u : ι → Fin q) :=
  M.biUnion fun x => A x (u x)

lemma Red.apart (p : Red B E a M R D f A) (u : ι → Fin q) :
    Disjoint (taken M A u) (B.p a) ∧ ∀ y, Disjoint (taken M A u) (B.P y) := by
  refine ⟨disjoint_left.mpr ?_,fun y => disjoint_left.mpr ?_⟩
  · intro z m h
    obtain ⟨x,l,k⟩ := mem_biUnion.mp m
    exact disjoint_left.mp (B.sep (p.mem _ l (u x)).2.1) (mem_inter.mp (p.sub _ l _ k)).2 h
  intro z m h
  obtain ⟨x,l,k⟩ := mem_biUnion.mp m
  exact disjoint_left.mp (B.stay _ y) (mem_inter.mp (p.sub _ l _ k)).2 h

def exceptional (B : Board ι β α) (M N : Finset ι) (R : Finset β) (a : β) :=
  (ordinarySide B N).filter fun y => a ∈ anchors B y M R

def bonus (B : Board ι β α) (M : Finset ι) (R : Finset β) :=
  univ.filter fun y => B.c y = false ∧ Fintype.card ι < (anchors B y M (univ \ R)).card

def blueList (B : Board ι β α) (M : Finset ι) (R : Finset β)
    (g : ι → Option ι → β) (t : Option ι) :=
  (bonus B M R).biUnion fun y => B.C y ∩ zone B M (univ \ R) (g y t)

def sides (B : Board ι β α) (M : Finset ι) (R : Finset β)
    (g : ι → Option ι → β) (b : Bool) (t : Option ι) :=
  if b then ∅ else blueList B M R g t

structure Blue (B : Board ι β α) (M : Finset ι) (R : Finset β)
    (g : ι → Option ι → β) : Prop where
  diff : ∀ y ∈ bonus B M R, Function.Injective (g y)
  ok : ∀ y ∈ bonus B M R, ∀ t, g y t ∈ anchors B y M (univ \ R)
variable {g : ι → Option ι → β} {t : Option ι}

lemma makeBlue (B : Board ι β α) (M : Finset ι) (h : a ∈ R) : ∃ g, Blue B M R g := by
  have ex (y : ι) : ∃ f : Option ι → β, y ∈ bonus B M R →
      Function.Injective f ∧ ∀ t, f t ∈ anchors B y M (univ \ R) := by
    by_cases m : y ∈ bonus B M R
    · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Option ι)
        (β:=↥(anchors B y M (univ \ R))) (by
          rw [Fintype.card_option,Fintype.card_coe]
          exact (mem_filter.mp m).2.2)
      exact ⟨fun t => e t,fun _ => ⟨fun _ _ k => e.injective (Subtype.ext k),fun t => (e t).property⟩⟩
    exact ⟨fun _ => a,fun v => (m v).elim⟩
  choose g p using ex
  exact ⟨g,fun y m => (p y m).1,fun y m => (p y m).2⟩

lemma Blue.region (p : Blue B M R g) (t) :
    blueList B M R g t ⊆ (univ \ R).biUnion B.p := by
  intro z m
  obtain ⟨y,n,l⟩ := mem_biUnion.mp m
  rcases mem_union.mp (mem_inter.mp l).2 with r|r
  · exact mem_biUnion.mpr ⟨_,(mem_filter.mp (p.ok y n t)).1,r⟩
  exact (mem_inter.mp r).2

lemma Blue.menu (p : Blue B M R g) (h : a ∈ R) : Menu B a (sides B M R g) := by
  constructor
  · rintro (_|_) t
    · apply disjoint_left.mpr
      intro z l k
      obtain ⟨e,m,n⟩ := mem_biUnion.mp (p.region t l)
      exact disjoint_left.mp (B.sep (by rintro rfl; exact (mem_sdiff.mp m).2 h : e ≠ a)) n k
    simp [sides]
  rintro (_|_) t x
  · apply disjoint_left.mpr
    intro z l k
    obtain ⟨e,_,n⟩ := mem_biUnion.mp (p.region t l)
    exact disjoint_left.mp (B.stay e x) n k
  simp [sides]

def idle (B : Board ι β α) (M : Finset ι) := univ.filter fun x => B.c x = true ∧ x ∉ M

lemma Blue.separated (p : Blue B M R g) (paint : ∀ x ∈ M, B.c x = true)
    (o : x ∈ idle B M) {r s : Option ι} (n : r ≠ s) :
    Disjoint (sides B M R g (!B.c x) r ∩ B.C x) (sides B M R g (!B.c x) s) := by
  have k := (mem_filter.mp o).2
  rw [k.1,Bool.not_true]
  have piece {t : Option ι} {z : α} (l : z ∈ B.C x) (m : z ∈ sides B M R g false t) :
      ∃ y ∈ bonus B M R, z ∈ B.C y ∧ z ∈ B.p (g y t) := by
    obtain ⟨y,b,h⟩ := mem_biUnion.mp (show z ∈ blueList B M R g t from m)
    obtain ⟨c,v⟩ := mem_inter.mp h
    refine ⟨y,b,c,?_⟩
    rcases mem_union.mp v with u|u
    · exact u
    obtain ⟨w,mw,a⟩ := mem_biUnion.mp (mem_inter.mp u).1
    have ne : x ≠ w := fun e => k.2 (e.symm ▸ mw)
    exact (disjoint_left.mp (B.paint _ _ ne (k.1.trans (paint w mw).symm)) l a).elim
  apply disjoint_left.mpr
  intro z a b
  obtain ⟨u,l⟩ := mem_inter.mp a
  obtain ⟨y,hy,cy,sy⟩ := piece l u
  obtain ⟨w,hw,cw,sw⟩ := piece l b
  by_cases e : y = w
  · subst w
    exact disjoint_left.mp (B.sep (fun h => n (p.diff y hy h) : g y r ≠ g y s)) sy sw
  exact disjoint_left.mp (B.paint _ _ e
    ((mem_filter.mp hy).2.1.trans (mem_filter.mp hw).2.1.symm)) cy cw

lemma Blue.index (p : Blue B M R g) (ds : Pairwise fun i j => Disjoint (E a i) (E a j))
    (h : a ∈ R) (paint : ∀ x ∈ M, B.c x = true)
    (core : ∀ x, B.c x = true → strong B E a x → x ∈ M) :
    ∃ t, ∀ x ∈ idle B M, ∀ i j,
      lost B E a x (sides B M R g) t i → lost B E a x (sides B M R g) t j → i = j := by
  let F := sides B M R g
  let spoil := fun x t => ∃ i j, i ≠ j ∧ lost B E a x F t i ∧ lost B E a x F t j
  have one (x) (m : x ∈ idle B M) (r s) (v : spoil x r) (w : spoil x s) : r = s := by
    by_contra ne
    have weak (u : B.c x = true) : ¬ strong B E a x := fun z => (mem_filter.mp m).2.2 (core x u z)
    have d := p.separated paint m ne
    obtain ⟨i,j,l,z,b⟩ := v
    obtain ⟨k,_,_,u,_⟩ := w
    exact l ((loss (p.menu h) ds weak d z u).trans (loss (p.menu h) ds weak d b u).symm)
  obtain ⟨T,l,r⟩ := leave (idle B M) spoil one
  have small : T.card < (univ : Finset (Option ι)).card := by
    rw [card_univ,Fintype.card_option]
    exact Nat.lt_succ_of_le (l.trans (card_le_univ _))
  obtain ⟨t,_,n⟩ := not_subset.mp (show ¬ univ ⊆ T from fun s => small.not_ge (card_le_card s))
  exact ⟨t,fun x m i j p q => Classical.byContradiction fun v => r t n x m ⟨i,j,v,p,q⟩⟩

def guardArea (B : Board ι β α) (M : Finset ι) (R : Finset β) :=
  (ordinarySide B (bonus B M R)).biUnion B.C

lemma coverDisjoint (B : Board ι β α) (M : Finset ι) (R : Finset β)
    (g : ι → Option ι → β) :
    Disjoint (guardArea B M R) (whole (sides B M R g) false) := by
  apply disjoint_left.mpr
  intro z l r
  obtain ⟨x,o,c⟩ := mem_biUnion.mp l
  obtain ⟨t,_,w⟩ := mem_biUnion.mp r
  obtain ⟨y,m,h⟩ := mem_biUnion.mp (show z ∈ blueList B M R g t from w)
  obtain ⟨b,n⟩ := (mem_filter.mp o).2
  exact disjoint_left.mp (B.paint x y (by rintro rfl; exact n m)
    (b.trans (mem_filter.mp m).2.1.symm)) c (mem_inter.mp h).1

def funds (Z : Finset α) (B : Board ι β α) (M : Finset ι) (R : Finset β)
    (g : ι → Option ι → β) (t : Option ι) (b : Bool) :=
  if b then Z else blueList B M R g t

lemma idleRed (p : Blue B M R g) (h : a ∈ R) (c : B.c x = true)
    (Z : Finset α) (v : ¬lost B E a x (sides B M R g) t i) :
    ∃ U H, Good B E a (funds Z B M R g t) (fun _ => guardArea B M R \ B.p a) i x U H := by
  obtain ⟨D,k⟩ := not_forall.mp v
  obtain ⟨ok,no⟩ := Classical.not_imp.mp k
  let S := B.C x \ cut B E a x (sides B M R g) t D i
  let U := S ∪ B.P x
  have w : B.W x S := reduce (B.dual x) no
  have sub : U ⊆ B.C x := union_subset sdiff_subset (B.own x).1
  have l := (p.menu h).stay false t x
  have b := B.stay a x
  have k : Disjoint (S ∩ E a i) (B.P x) := by
    have r : Disjoint (whole (sides B M R g) false) (B.P x) := by
      refine disjoint_left.mpr ?_
      intro z m n
      obtain ⟨u,_,h⟩ := mem_biUnion.mp m
      exact disjoint_left.mp ((p.menu ‹a ∈ R›).stay _ u _) h n
    simp only [S,cut,arm,c,↓reduceIte,Bool.not_true,disjoint_left,mem_union,mem_sdiff,
      mem_inter] at r b ⊢
    grind
  have ch : choices (B.W x) U (B.P x) (E a i) (B.c x) := by
    rw [c]
    exact single (B.own x).2 w subset_union_right subset_union_left k (by simp)
  refine ⟨U,B.P x,ch,sub,subset_union_right,?_,fun _ => ⟨subset_union_left,?_,?_⟩,by simp [c]⟩
  · simp only [U,S,funds,cut,sides,c,Bool.not_true,↓reduceIte,disjoint_left,mem_union,mem_sdiff] at l ⊢
    grind
  · intro r
    apply ok c
    refine project (B:=B) (E:=E) (a:=a) (x:=x) ?_ r
    simp only [S,U,cut,arm,c,↓reduceIte,disjoint_left,mem_union,mem_inter,mem_sdiff] at b ⊢
    grind
  have z := coverDisjoint B M R g
  have d := (p.menu h).clear false
  simp only [S,U,cut,arm,c,↓reduceIte,Bool.not_true,subset_iff,disjoint_left,mem_union,
    mem_inter,mem_sdiff] at z d ⊢
  grind

lemma apartPools (p : Red B E a M R D f A) (r : Blue B M R g) (x) (m : x ∈ M) (s : Fin q)
    (t) : Disjoint (B.C x ∩ B.p (f x s)) (blueList B M R g t) := by
  apply disjoint_left.mpr
  intro z h v
  obtain ⟨b,o,k⟩ := mem_biUnion.mp (r.region t v)
  have ne : f x s ≠ b := fun eq => (mem_sdiff.mp o).2 (eq ▸ (p.mem x m s).1)
  exact disjoint_left.mp (B.sep ne) (mem_inter.mp h).2 k

lemma enabledBlue (p : Red B E a M R D f A) (r : Blue B M R g) (h : a ∈ R)
    (m : x ∈ bonus B M R)
    (ok : localPair B x (zone B M (univ \ R) (g x t)) (E a i)) :
    ∃ U H, Good B E a (funds (taken M A u) B M R g t)
      (fun _ => guardArea B M R \ B.p a) i x U H := by
  obtain ⟨L,T,s,l,v,w,d⟩ := ok
  let U := L ∪ T
  have out : U ⊆ B.C x := (union_subset s l).trans inter_subset_left
  have z : U ⊆ B.P x ∪ blueList B M R g t := by
    intro e k
    obtain ⟨b,a⟩ := mem_inter.mp (union_subset s l k)
    exact mem_union.mpr ((mem_union.mp a).imp_right fun q =>
      mem_biUnion.mpr ⟨x,m,mem_inter.mpr ⟨b,q⟩⟩)
  have c := (mem_filter.mp m).2.1
  have pair : choices (B.W x) U U (E a i) (B.c x) := by
    rw [c]
    refine ⟨fun b => if b then T else L,?_,?_,?_,inter_subset_left.trans subset_union_left,?_⟩
    · rintro (_|_)
      · exact v
      exact w
    · rintro (_|_)
      · exact subset_union_left
      exact subset_union_right
    · rintro (_|_) _
      · exact subset_union_left
      exact subset_union_right
    simp only [disjoint_left,mem_inter,Bool.false_eq_true,↓reduceIte] at d ⊢
    grind
  refine ⟨U,U,pair,out,Subset.rfl,?_,by simp [c],fun _ => ⟨z.trans subset_union_left,?_⟩⟩
  · rw [c,Bool.not_false]
    change Disjoint U (taken M A u)
    apply (disjoint_union_left.mpr ⟨((p.apart u).2 x).symm,?_⟩).mono_left z
    apply disjoint_left.mpr
    intro e b k
    obtain ⟨y,n,j⟩ := mem_biUnion.mp k
    exact disjoint_left.mp (apartPools p r y n (u y) t) (p.sub _ n _ j) b
  exact (disjoint_union_left.mpr ⟨(B.stay a x).symm,
    show Disjoint (blueList B M R g t) (B.p a) from (r.menu h).out false t⟩).mono_left z

lemma idleBlue (p : Red B E a M R D f A) (o : x ∈ ordinarySide B (bonus B M R))
    (v : ¬ bill B E a (taken M A u) x i) (g : ι → Option ι → β) (t : Option ι) :
    ∃ U H, Good B E a (funds (taken M A u) B M R g t)
      (fun _ => guardArea B M R \ B.p a) i x U H := by
  obtain ⟨U,H,w,l,k,z,g1,g2⟩ := blueOffer (p.apart u |>.2 x) v
  have c := (mem_filter.mp o).2.1
  have s : H ⊆ guardArea B M R := (k.trans l).trans (subset_biUnion_of_mem B.C o)
  refine ⟨U,H,by rw [c]; exact w,l,k,by rw [c]; exact z,by simp [c],fun _ => ⟨?_,g1⟩⟩
  simp only [subset_iff,disjoint_left,mem_inter,mem_sdiff,mem_union] at g1 g2 s ⊢
  grind

def arena (B : Board ι β α) (M : Finset ι) (R : Finset β) (a : β) :=
  M.biUnion B.C ∩ (R.erase a).biUnion B.p

lemma arenaOut (B : Board ι β α) (M : Finset ι) (R : Finset β) (a : β) (y : ι) :
    Disjoint (arena B M R a) (B.p a ∪ B.P y) := by
  apply disjoint_left.mpr
  intro g k r
  obtain ⟨b,n,h⟩ := mem_biUnion.mp (mem_inter.mp k).2
  exact disjoint_left.mp (disjoint_union_right.mpr
    ⟨B.sep (mem_erase.mp n).1,B.stay b y⟩) h r

lemma arenaBills (ds : Pairwise fun i j => Disjoint (E a i) (E a j))
    {H K : Finset α} (s : H ⊆ arena B M R a) (t : K ⊆ arena B M R a)
    (r : charged B E a H y) (w : charged B E a K y) :
    ∃ U T, U ⊆ B.C y ∩ (B.P y ∪ zone B M R a) ∧ T ⊆ B.C y ∩ (B.P y ∪ zone B M R a) ∧
      B.W y U ∧ B.W y T ∧ U ∩ T ⊆ H ∩ K := by
  obtain ⟨i,_,_,v,_⟩ := r
  obtain ⟨j,n,z⟩ := hot.next (V:=B.W y) (H:=K) (P:=B.p a ∪ B.P y) (E:=E a) w i
  let L (A : Finset α) (k : τ) := B.C y ∩ (A ∪ ((B.p a ∪ B.P y) ∩ E a k))
  have sub (A : Finset α) (h : A ⊆ arena B M R a) (k : τ) :
      L A k ⊆ B.C y ∩ (B.P y ∪ zone B M R a) := by
    have p : A ⊆ M.biUnion B.C ∩ R.biUnion B.p := h.trans
      (inter_subset_inter Subset.rfl (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)))
    simp only [L,zone,subset_iff,mem_inter,mem_union] at p ⊢
    grind
  refine ⟨L H i,L K j,sub _ s _,sub _ t _,(mms_self_dual_local (B.dual y) _).mpr v,
    (mms_self_dual_local (B.dual y) _).mpr z,?_⟩
  have d := ds n
  have e := (arenaOut B M R a y).mono_left s
  have p := (arenaOut B M R a y).mono_left t
  simp only [L,subset_iff,disjoint_left,mem_inter,mem_union] at d e p ⊢
  grind

def boardAt (B : Board ι β α) (M : Finset ι) (R : Finset β) (a : β) (x : ι) :=
  B.C x ∩ arena B M R a

def seek (B : Board ι β α) (E : β → τ → Finset α) (a : β)
    (M : Finset ι) (R : Finset β) (x : ι) (S : Finset α) :=
  (x ∈ M → ∃ e ∈ R, e ≠ a ∧ strong B E e x ∧ hot (B.W x) (B.p e ∩ S) (B.P x) (E e)) ∧
  (x ∈ ordinarySide B (bonus B M R) → ¬ charged B E a (boardAt B M R a x \ S) x)

lemma blueStart (paint : ∀ x ∈ M, B.c x = true)
    (ds : Pairwise fun i j => Disjoint (E a i) (E a j))
    (c : B.c y = false) (S : Finset α) (s : S ⊆ boardAt B M R a y) :
    seek B E a M R y S ∨ seek B E a M R y (boardAt B M R a y \ S) := by
  have out : y ∉ M := fun m => by have l := paint y m; simp [c] at l
  by_cases r : charged B E a (boardAt B M R a y \ S) y
  · right
    refine ⟨fun m => (out m).elim,fun _ v => ?_⟩
    rw [Finset.sdiff_sdiff_eq_self s] at v
    obtain ⟨U,T,_,l,w,z,d⟩ := arenaBills ds
      (sdiff_subset.trans (inter_subset_right : boardAt B M R a y ⊆ arena B M R a))
      (s.trans inter_subset_right) r v
    apply ((B.dual y).2 _).mp w
    apply (B.dual y).1 _ _ _ z
    intro k h
    exact mem_sdiff.mpr ⟨(mem_inter.mp (l h)).1,fun m => by
      obtain ⟨r,t⟩ := mem_inter.mp (d (mem_inter.mpr ⟨m,h⟩))
      exact (mem_sdiff.mp r).2 t⟩
  exact Or.inl ⟨fun m => (out m).elim,fun _ => r⟩

lemma blueWait (paint : ∀ x ∈ M, B.c x = true)
    (ds : Pairwise fun i j => Disjoint (E a i) (E a j)) (h : a ∈ R)
    (c : B.c y = false) (o : y ∉ exceptional B M (bonus B M R) R a) :
    MmsPicking.play (boardAt B M R a y) (seek B E a M R y) false := by
  let W (K : Finset α) := y ∈ ordinarySide B (bonus B M R) ∧ charged B E a K y
  have m : Monotone W := fun _ _ b r => ⟨r.1,chargeOn (fun _ _ k => b k) r.2⟩
  have part : ∀ S ⊆ boardAt B M R a y, seek B E a M R y S ∨ W (boardAt B M R a y \ S) := by
    intro S _
    by_cases t : W (boardAt B M R a y \ S)
    · exact Or.inr t
    exact Or.inl ⟨fun u => by have z := paint y u; simp [c] at z,fun u p => t ⟨u,p⟩⟩
  apply (MmsPicking.cross _ _ _ part).2.resolve_left
  intro v
  have ne : (boardAt B M R a y).Nonempty := by
    by_contra t
    obtain ⟨_,_,n,p,q⟩ := ((MmsPicking.finish t _).mp v).2
    have d := ds n
    apply ((B.dual y).2 _).mp p
    apply (B.dual y).1 _ _ _ ((mms_self_dual_local (B.dual y) _).mpr q)
    simp only [subset_iff,mem_inter,mem_union,notMem_empty,false_or,mem_sdiff,disjoint_left] at d ⊢
    grind
  obtain ⟨g,_,S,T,s,t,⟨b,r⟩,⟨_,l⟩,k⟩ := MmsPicking.tip m ne v
  obtain ⟨U,V,r1,r2,r3,r4,r5⟩ := arenaBills ds (s.trans inter_subset_right)
    (t.trans inter_subset_right) r l
  have clear (I : Finset α) (z : g ∉ I) : localPair B y (zone B M R a) I := by
    refine ⟨U,V,r1,r2,r3,r4,disjoint_left.mpr ?_⟩
    intro u p q
    have e := mem_singleton.mp (k (r5 (mem_inter.mpr ⟨(mem_inter.mp p).1,q⟩)))
    exact z (e ▸ (mem_inter.mp p).2)
  apply o
  refine mem_filter.mpr ⟨b,mem_filter.mpr ⟨h,?_⟩⟩
  intro I J d
  by_cases u : g ∈ I
  · exact Or.inr (clear J (fun t => disjoint_left.mp d u t))
  exact Or.inl (clear I u)

lemma redWait (paint : ∀ x ∈ M, B.c x = true)
    (deg : ∀ x ∈ M, q ≤ (R.filter fun h => h ≠ a ∧ strong B E h x).card)
    (c : B.c x = true) (H : Finset α) (low : H.card + 2 ≤ q) :
    MmsPicking.play (boardAt B M R a x \ H) (seek B E a M R x) false := by
  have out : x ∉ ordinarySide B (bonus B M R) := by simp [ordinarySide,c]
  have cut (D : Finset α) (l : D.card < q) (S : Finset α) :
      seek B E a M R x S ∨ seek B E a M R x ((boardAt B M R a x \ D) \ S) := by
    by_cases u : x ∈ M
    · let A := R.filter fun h => h ≠ a ∧ strong B E h x
      have ex : ∃ e ∈ A, Disjoint (B.p e) D := by
        by_contra! n
        have get (e : ↥A) : ∃ z, z ∈ B.p e ∧ z ∈ D :=
          not_disjoint_iff.mp (n e e.property)
        choose z ok using get
        let f : ↥A → ↥D := fun e => ⟨z e,(ok e).2⟩
        have inj : Function.Injective f := by
          intro e w b
          have t : z e = z w := congrArg Subtype.val b
          apply Subtype.ext
          by_contra ne
          exact disjoint_left.mp (B.sep ne) (ok e).1 (t.symm ▸ (ok w).1)
        have d := Fintype.card_le_of_injective f inj
        rw [Fintype.card_coe,Fintype.card_coe] at d
        exact l.not_ge ((deg x u).trans d)
      obtain ⟨e,m,d⟩ := ex
      obtain ⟨r,n,g⟩ := mem_filter.mp m
      rcases g S with v|v
      · exact Or.inl ⟨fun _ => ⟨e,r,n,g,v⟩,fun z => (out z).elim⟩
      right
      refine ⟨fun _ => ⟨e,r,n,g,project (B:=B) (E:=E) (a:=e) (x:=x) ?_ v⟩,
        fun z => (out z).elim⟩
      intro i b k
      obtain ⟨p,o⟩ := mem_sdiff.mp k
      exact mem_inter.mpr ⟨p,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr
        ⟨b,mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,u,b⟩,mem_biUnion.mpr
          ⟨e,mem_erase.mpr ⟨n,r⟩,p⟩⟩⟩,fun t => disjoint_left.mp d p t⟩,o⟩⟩
    exact Or.inl ⟨fun z => (u z).elim,fun z => (out z).elim⟩
  have mono : Monotone (seek B E a M R x) := by
    intro S T l v
    refine ⟨fun u => ?_,fun z => (out z).elim⟩
    obtain ⟨e,r,n,k,l'⟩ := v.1 u
    exact ⟨e,r,n,k,project (B:=B) (E:=E) (a:=e) (x:=x)
      (fun _ _ h => inter_subset_inter Subset.rfl l h) l'⟩
  by_cases h : (boardAt B M R a x \ H).Nonempty
  · apply (MmsPicking.second h).mpr
    intro z _
    rw [←sdiff_singleton_eq_erase,sdiff_sdiff]
    apply MmsPicking.start mono
    have b : (H ∪ {z}).card < q := by
      apply (card_union_le _ _).trans_lt
      rw [card_singleton]
      omega
    exact fun S _ => cut _ b S
  exact (MmsPicking.finish h _).mpr ((MmsPicking.finish h _).mp
    (MmsPicking.start mono (fun S _ => cut H (by omega) S)))

lemma selectMoves (B : Board ι β α) (E : β → τ → Finset α)
    (ds : Pairwise fun i j => Disjoint (E a i) (E a j)) (h : a ∈ R)
    (paint : ∀ x ∈ M, B.c x = true)
    (deg : ∀ x ∈ M, q ≤ (R.filter fun h => h ≠ a ∧ strong B E h x).card)
    (cost : (exceptional B M (bonus B M R) R a).card + 2 ≤ q) :
    ∃ (f : ι → Fin 1 → β) (A : ι → Fin 1 → Finset α) (u : ι → Fin 1), Red B E a M R ∅ f A ∧
      ∀ y ∈ ordinarySide B (bonus B M R), ¬ charged B E a (taken M A u) y := by
  let V := exceptional B M (bonus B M R) R a
  have mono (x) : Monotone (seek B E a M R x) := by
    intro S T l v
    refine ⟨fun u => ?_,fun o z => v.2 o (chargeOn (fun _ _ w =>
      sdiff_subset_sdiff Subset.rfl l w) z)⟩
    obtain ⟨e,r,n,k,l'⟩ := v.1 u
    exact ⟨e,r,n,k,project (B:=B) (E:=E) (a:=e) (x:=x)
      (fun _ _ h => inter_subset_inter Subset.rfl l h) l'⟩
  obtain ⟨A,ok,d⟩ := MmsPicking.coordinate (boardAt B M R a) (seek B E a M R) B.c V
    (fun i j ne c => (B.paint _ _ ne c).mono inter_subset_left inter_subset_left) mono
    (fun i o => (mem_filter.mp (mem_filter.mp o).1).2.1)
    (fun i c => MmsPicking.start (mono i) (blueStart paint ds c))
    (fun i c o => blueWait paint ds h c o)
    (fun i c H l => redWait paint deg c H ((Nat.add_le_add_right l 2).trans cost))
  have ex (x) : ∃ e, x ∈ M → e ∈ R ∧ e ≠ a ∧ strong B E e x ∧
      hot (B.W x) (B.p e ∩ A x) (B.P x) (E e) := by
    by_cases u : x ∈ M
    · obtain ⟨e,r,l⟩ := (ok x).2.1 u
      exact ⟨e,fun _ => ⟨r,l⟩⟩
    exact ⟨a,fun v => (u v).elim⟩
  choose f v using ex
  let L (x : ι) (_ : Fin 1) := B.p (f x) ∩ A x
  refine ⟨fun x _ => f x,L,fun _ => 0,⟨paint,fun _ _ _ _ _ => Subsingleton.elim ..,
    fun x m _ => ⟨(v x m).1,(v x m).2.1,(v x m).2.2.1⟩,?_,
    fun x m _ => (v x m).2.2.2,fun _ _ _ => Or.inr (by simp)⟩,?_⟩
  · intro x _ _ z k
    exact mem_inter.mpr ⟨(mem_inter.mp ((ok x).1 (mem_inter.mp k).2)).1,(mem_inter.mp k).1⟩
  intro y o r
  apply (ok y).2.2 o
  refine chargeOn (fun z c k => ?_) r
  obtain ⟨x,m,b⟩ := mem_biUnion.mp k
  have p := (mem_inter.mp b).2
  have ne : x ≠ y := fun e => by
    have w := paint x m
    have u := (mem_filter.mp o).2.1
    grind
  exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨c,(mem_inter.mp ((ok x).1 p)).2⟩,
    fun l => disjoint_left.mp (d ne) p l⟩

lemma impossible (sz : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ¬ works B a (E a)) (h : a ∈ R) 
    (paint : ∀ x ∈ M, B.c x = true)
    (core : ∀ x, B.c x = true → strong B E a x → x ∈ M)
    (deg : ∀ x ∈ M, q ≤ (R.filter fun e => e ≠ a ∧ strong B E e x).card)
    (cost : (exceptional B M (bonus B M R) R a).card + 2 ≤ q) : False := by
  obtain ⟨f,A,u,p,free⟩ := selectMoves B E (ds a) h paint deg cost
  obtain ⟨g,r⟩ := makeBlue B M h
  obtain ⟨t,ok⟩ := r.index (ds a) h paint core
  let Z := funds (taken M A u) B M R g t
  let K := fun _ : Bool => guardArea B M R \ B.p a
  let fail (x : ι) (i : τ) := ¬ ∃ U H, Good B E a Z K i x U H
  have one (x : ι) (_ : x ∈ (univ : Finset ι)) (i j : τ) (l : fail x i) (w : fail x j) : i = j := by
    by_contra n
    have ij := ds a n
    by_cases m : x ∈ M
    · have c := paint x m
      have active {i} (e : fail x i) :
          ¬ hot (B.W x) (B.p (f x (u x)) \ E a i) (B.P x) (E (f x (u x))) := by
        intro v
        apply e
        apply doubled ds (p.mem _ m (u x)).2.1 ((p.sub _ m (u x)).trans inter_subset_right)
          _ _ _ (p.act _ m (u x)) v
        · rw [c]
          exact subset_biUnion_of_mem (fun y => A y (u y)) m
        · rw [c]
          exact apartPools p r _ m _ t
        rw [c]
        exact ((r.menu h).stay false t x).symm
      exact trimOnce ds (p.mem _ m (u x)).2.2 ij (active l) (active w)
    cases c : B.c x
    · by_cases o : x ∈ bonus B M R
      · rcases (mem_filter.mp (r.ok x o t)).2 _ _ ij with v|v
        · exact l (enabledBlue p r h o v)
        exact w (enabledBlue p r h o v)
      have b : x ∈ ordinarySide B (bonus B M R) := mem_filter.mpr ⟨mem_univ _,c,o⟩
      exact free x b ⟨i,j,n,Classical.byContradiction fun v => l (idleBlue p b v g t),
        Classical.byContradiction fun v => w (idleBlue p b v g t)⟩
    have b : x ∈ idle B M := mem_filter.mpr ⟨mem_univ _,c,m⟩
    exact n (ok x b i j (Classical.byContradiction fun v => l (idleRed r h c _ v))
      (Classical.byContradiction fun v => w (idleRed r h c _ v)))
  obtain ⟨T,k,v⟩ := leave univ fail one
  have small : T.card < (univ : Finset τ).card := by simp only [card_univ] at k ⊢; omega
  obtain ⟨i,_,l⟩ := not_subset.mp (show ¬ univ ⊆ T from fun s => small.not_ge (card_le_card s))
  exact run (Z:=Z) (K:=K) (i:=i) sz ds bad fun x =>
    Classical.byContradiction (v i l x (mem_univ _))

end
end MmsTwice

open scoped Classical in
theorem mms_private_palette_reduction {ι β α τ : Type}
    [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
    [Fintype ι] [Fintype β] [Fintype τ]
    (C P : ι → Finset α) (W : ι → Finset α → Prop) (c : ι → Bool)
    (p : β → Finset α) (Q : β → Finset α) (Z : β → Finset α → Prop) :
    Fintype.card ι + 2 ≤ Fintype.card τ →
    (∀ (S : ι → Finset β) (L : ι → Finset ι → Finset β → Finset β),
      (∀ y M R, L y M R ⊆ R) →
      (∀ y M N R T, M ⊆ N → R ⊆ T → L y M R ⊆ L y N T) →
      ∃ (M : Finset ι) (R : Finset β) (a : β) (q : ℕ) (V : Finset ι),
        a ∈ R ∧ 2 ≤ q ∧
        (∀ x ∈ M, c x = true) ∧ (∀ x, c x = true → a ∈ S x → x ∈ M) ∧
        (∀ x ∈ M, q ≤ ((R ∩ S x).erase a).card) ∧
        (∀ y, c y = false → a ∈ L y M R →
          (L y M (Finset.univ \ R)).card ≤ Fintype.card ι → y ∈ V) ∧
        V.card + 2 ≤ q) →
    (∀ x, mms_self_dual (C x) (W x)) →
    (∀ x, P x ⊆ C x ∧ W x (P x)) →
    (Pairwise fun x y => Disjoint (P x) (C y)) →
    (∀ x y, x ≠ y → c x = c y → Disjoint (C x) (C y)) →
    (Pairwise fun e f => Disjoint (p e) (p f)) →
    (∀ e x, Disjoint (p e) (P x)) → (∀ e, Disjoint (p e) (Q e)) →
    (∀ e x, Disjoint (Q e) (C x)) →
    (∀ e, mms_self_dual (p e ∪ Q e) (Z e)) → (∀ e, Z e (Q e)) →
    ∃ e, ∀ D : τ → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) →
      ∃ (j : τ) (S T : Option ι → Finset α),
        (∀ x, W x (S (some x)) ∧ W x (T (some x))) ∧ Z e (S none) ∧ Z e (T none) ∧
        (Pairwise fun x y => Disjoint (S x) (S y)) ∧
        (Pairwise fun x y => Disjoint (T x) (T y)) ∧
        Disjoint ((Finset.univ.biUnion S) ∩ D j) (Finset.univ.biUnion T) := by
  classical
  intro size palette dual own apart paint sep stay pq free guest ready
  by_contra no
  let B : MmsPins.Board ι β α :=
    ⟨C,P,W,c,p,fun _ => ∅,Q,Z,dual,own,apart,paint,sep,stay,pq,free,guest,ready⟩
  have get (e) : ∃ D : τ → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) ∧
      ¬ MmsPins.works B e D := by
    by_contra bad
    exact no ⟨e,fun D d => Classical.byContradiction fun w => bad ⟨D,d,w⟩⟩
  choose E ds bad using get
  let S := fun x => Finset.univ.filter fun h => MmsPins.strong B E h x
  obtain ⟨M,R,a,q,V,h,hq,m,core,deg,exc,cost⟩ := palette S (MmsTwice.anchors B)
    (fun _ _ _ => Finset.filter_subset ..) (fun y _ _ _ _ u v => MmsTwice.monoAnchor B y u v)
  apply MmsTwice.impossible (M:=M) size ds (bad a) h m
  · exact fun x b k => core x b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩)
  · intro x w
    apply (deg x w).trans
    apply Finset.card_le_card
    intro e k
    obtain ⟨n,v⟩ := Finset.mem_erase.mp k
    obtain ⟨u,l⟩ := Finset.mem_inter.mp v
    exact Finset.mem_filter.mpr ⟨u,n,(Finset.mem_filter.mp l).2⟩
  have e : MmsTwice.exceptional B M (MmsTwice.bonus B M R) R a ⊆ V := by
    intro y k
    obtain ⟨l,w⟩ := Finset.mem_filter.mp k
    obtain ⟨b,n⟩ := (Finset.mem_filter.mp l).2
    exact exc y b w (le_of_not_gt fun u => n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,u⟩))
  exact (Nat.add_le_add_right (Finset.card_le_card e) 2).trans cost
