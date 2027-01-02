import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSharpFanUpperBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanProjectionInequality
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanProjectionCredit
import AFTD.Kb.Tcs.TwoWeaklyCompatibleProjectedFanMarkers
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTriangleLoss
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanMarkerSynchronization
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible

/-!
# two_weakly_compatible_proper_fan_bound

Topic: combinatorics   Node: 1e81e3d752ed

Provenance: original. Related work: OP-3554, experiments 101448 and 101450. Reuses the two-anchor obstruction in arXiv:2612.01710 section 2 and the triangle order constraints of AFTD, with a new deletion induction on the proper nonsingleton parts.

For any family S of subsets of Fin n and any subsets A,P of Fin n suppose OP2807.Bridge.Fan S A P and 2-weak compatibility of S. The fan condition OP2807.Bridge.Fan S A P says that P consists of three tags, is disjoint from A, and A with each individual tag added is represented. A set V is represented, written OP2807.Bridge.Side S V, if V or its complement belongs to S. Write X for the complement of A ∪ P, and m and k for the sizes of A and X. Assume m ≥ 4 and k ≥ 3. Fix any i in X. Assume every V of size at most two is represented. Let r be the cardinality of SplitAccount.lastFace S A P i. It counts pairs differing exactly by i after removing the other members of X and merging repetitions in the following rows. Use represented sides with at least three labels on each shore meeting P in at most one point and A in at least two, and missing at least one of A whenever they meet P. Then r ≤ 2(m−2). Further, if 5 ≤ m and r = 2(m−2), there exists t in P for which the cardinality of SplitCredit.Cards S A P i t is zero. This counts the lower members of those pairs having tag set exactly {t}.
-/

set_option maxHeartbeats 2400000
namespace SplitProper
open Finset SplitCredit SplitThree
variable {n : ℕ} {A B C D : Finset (Fin n)} {x y z : Fin n}
  {F G H : Finset (Finset (Fin n))}

structure Path (A : Finset (Fin n)) (F : Finset (Finset (Fin n))) : Prop where
  chain : ChainOn A F
  top : A ∈ F
  two : ∀ B ∈ F, 2 ≤ B.card

def short (F : Finset (Finset (Fin n))) (x : Fin n) :=
  (F.image (fun B => B.erase x)).filter (fun B => 2 ≤ B.card)

def Tall (A : Finset (Fin n)) (F : Finset (Finset (Fin n))) :=
  A.card ≤ F.card + 1

def Order (A : Finset (Fin n)) (F G H : Finset (Finset (Fin n))) :=
  ∀ x ∈ A, ∀ y ∈ A, Sep F x y → Sep G x y → Sep H x y →
    Ahead F G H x y ∨ Ahead F G H y x

def Stop (A : Finset (Fin n)) (F G H : Finset (Finset (Fin n))) :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → Ahead F G H x z → Ahead F G H y z → False

end SplitProper
namespace SplitProper
open Finset SplitCredit SplitThree
variable {n : ℕ} {A : Finset (Fin n)} {F : Finset (Finset (Fin n))}

/-- Across a missing rank, at least two labels enter together. Erasing
any one of them from a later set cannot give another set in the chain. -/
lemma Path.gap_tied (f : Path A F) (tf : ¬Tall A F) :
    ∃ B ∈ F, ∃ D : Finset (Fin n), D ⊆ B ∧ 2 ≤ D.card ∧
      (∀ x ∈ D, ∀ C ∈ F, x ∈ C → 3 ≤ C.card ∧ C.erase x ∉ F) ∧
      ∀ x ∈ D, ∀ y ∈ D, ¬Sep F x y := by
  have less : (F.image Finset.card).card < (Icc 2 A.card).card := by
    have bound : (F.image Finset.card).card ≤ F.card := card_image_le
    rw [Nat.card_Icc]
    unfold Tall at tf
    omega
  obtain ⟨k,hk,miss⟩ := exists_mem_notMem_of_card_lt_card less
  obtain ⟨lo,hi⟩ := mem_Icc.mp hk
  have skip (C) (hC : C ∈ F) : C.card ≠ k := fun e => miss (mem_image.mpr ⟨C,hC,e⟩)
  have top : k < A.card := lt_of_le_of_ne hi (skip A f.top).symm
  obtain ⟨B,hB,small⟩ := exists_min_image (F.filter (fun C => k < C.card)) Finset.card
    ⟨A,mem_filter.mpr ⟨f.top,top⟩⟩
  obtain ⟨b,kb⟩ := mem_filter.mp hB
  have above (C) (hC : C ∈ F) (kc : k < C.card) : B ⊆ C := by
    rcases f.chain.2 B b C hC with s|s
    · exact s
    exact (eq_of_subset_of_card_le s (small C (mem_filter.mpr ⟨hC,kc⟩))).symm.subset
  have below : ∃ L : Finset (Fin n), L.card < k ∧ ∀ C ∈ F, C.card < k → C ⊆ L := by
    let R := F.filter (fun C => C.card < k)
    by_cases ne : R.Nonempty
    · obtain ⟨L,hL,large⟩ := exists_max_image R Finset.card ne
      obtain ⟨l,lk⟩ := mem_filter.mp hL
      refine ⟨L,lk,?_⟩
      intro C hC ck
      rcases f.chain.2 C hC L l with s|s
      · exact s
      exact (eq_of_subset_of_card_le s (large C (mem_filter.mpr ⟨hC,ck⟩))).symm.subset
    exact ⟨∅,by rw [card_empty]; omega,fun C hC ck => (ne ⟨C,mem_filter.mpr ⟨hC,ck⟩⟩).elim⟩
  obtain ⟨L,lk,lower⟩ := below
  have enters {x : Fin n} (hx : x ∈ B \ L) {C : Finset (Fin n)} (hC : C ∈ F)
      (xc : x ∈ C) : k < C.card := by
    have ne := skip C hC
    by_contra bad
    exact (mem_sdiff.mp hx).2 (lower C hC (by omega) xc)
  refine ⟨B,b,B \ L,sdiff_subset,?_,?_,?_⟩
  · have count := card_sdiff_add_card_inter B L
    have le : (B ∩ L).card ≤ L.card := card_le_card inter_subset_right
    omega
  · intro x hx C hC xc
    have kc := enters hx hC xc
    refine ⟨by omega,?_⟩
    intro he
    have ne := skip _ he
    have ec := card_erase_of_mem xc
    exact notMem_erase x C (above _ he (by omega) (mem_sdiff.mp hx).1)
  intro x hx y hy sep
  obtain ⟨C,hC,s|s⟩ := sep
  · exact s.2 (above C hC (enters hx hC s.1) (mem_sdiff.mp hy).1)
  exact s.2 (above C hC (enters hy hC s.1) (mem_sdiff.mp hx).1)

lemma Path.gap (f : Path A F) (tf : ¬Tall A F) :
    ∃ B ∈ F, ∃ D : Finset (Fin n), D ⊆ B ∧ 2 ≤ D.card ∧
      ∀ x ∈ D, ∀ C ∈ F, x ∈ C → 3 ≤ C.card ∧ C.erase x ∉ F := by
  obtain ⟨B,b,D,db,sz,h,_⟩ := f.gap_tied tf
  exact ⟨B,b,D,db,sz,h⟩

end SplitProper
namespace SplitProper
open Finset SplitCredit SplitThree
variable {n : ℕ} {A : Finset (Fin n)} {x : Fin n}
  {F G : Finset (Finset (Fin n))}

lemma Path.shrink (f : Path A F) (ha : 3 ≤ A.card) (hx : x ∈ A) :
    Path (A.erase x) (short F x) := by
  refine ⟨⟨?_,?_⟩,?_,fun _ h => (mem_filter.mp h).2⟩
  · intro B hB
    obtain ⟨C,hC,rfl⟩ := mem_image.mp (mem_filter.mp hB).1
    exact erase_subset_erase x (f.chain.1 C hC)
  · intro B hB C hC
    obtain ⟨D,hD,rfl⟩ := mem_image.mp (mem_filter.mp hB).1
    obtain ⟨E,hE,rfl⟩ := mem_image.mp (mem_filter.mp hC).1
    exact (f.chain.2 D hD E hE).imp (erase_subset_erase x) (erase_subset_erase x)
  · refine mem_filter.mpr ⟨mem_image.mpr ⟨A,f.top,rfl⟩,?_⟩
    have := card_erase_add_one hx
    omega

private lemma keep_size (f : Path A F) (sub : G ⊆ F)
    (good : ∀ B ∈ G, x ∈ B → 3 ≤ B.card ∧ B.erase x ∉ F) :
    G.card ≤ (short F x).card := by
  have inj : Set.InjOn (fun B : Finset (Fin n) => B.erase x) (G : Set (Finset (Fin n))) := by
    intro B hB C hC e
    change B.erase x = C.erase x at e
    by_cases xb : x ∈ B
    · by_cases xc : x ∈ C
      · exact (insert_erase xb).symm.trans ((congrArg (insert x) e).trans (insert_erase xc))
      rw [erase_eq_of_notMem xc] at e
      exact ((good B hB xb).2 (by rw [e]; exact sub hC)).elim
    rw [erase_eq_of_notMem xb] at e
    by_cases xc : x ∈ C
    · exact ((good C hC xc).2 (by rw [← e]; exact sub hB)).elim
    rwa [erase_eq_of_notMem xc] at e
  rw [← card_image_of_injOn inj]
  apply card_le_card
  intro B hB
  obtain ⟨C,hC,rfl⟩ := mem_image.mp hB
  refine mem_filter.mpr ⟨mem_image.mpr ⟨C,sub hC,rfl⟩,?_⟩
  change 2 ≤ (C.erase x).card
  by_cases xc : x ∈ C
  · have large := (good C hC xc).1
    have sz := card_erase_add_one xc
    omega
  rw [erase_eq_of_notMem xc]
  exact f.two C (sub hC)

lemma Path.stay (f : Path A F) (hx : x ∈ A)
    (good : ∀ B ∈ F, x ∈ B → 3 ≤ B.card ∧ B.erase x ∉ F) :
    F.card ≤ (short F x).card :=
  keep_size f (Subset.refl F) good

lemma Path.loss (f : Path A F) (hx : x ∈ A) :
    F.card ≤ (short F x).card + 1 := by
  obtain ⟨B,hB,least⟩ := exists_min_image (F.filter (fun C => x ∈ C)) Finset.card
    ⟨A,mem_filter.mpr ⟨f.top,hx⟩⟩
  obtain ⟨bf,xb⟩ := mem_filter.mp hB
  have bound : (F.erase B).card ≤ (short F x).card := by
    refine keep_size f (erase_subset B F) ?_
    intro C hC xc
    obtain ⟨ne,cf⟩ := mem_erase.mp hC
    have cb : ¬ C ⊆ B := fun s =>
      ne (eq_of_subset_of_card_le s (least C (mem_filter.mpr ⟨cf,xc⟩)))
    have bc := (f.chain.2 B bf C cf).resolve_right cb
    have lt := card_lt_card (show B ⊂ C from ⟨bc,cb⟩)
    constructor
    · have := f.two B bf
      omega
    intro bad
    rcases f.chain.2 B bf (C.erase x) bad with s|s
    · exact (mem_erase.mp (s xb)).1 rfl
    apply cb
    intro y hy
    by_cases yx : y = x
    · exact yx.symm ▸ xb
    exact s (mem_erase.mpr ⟨yx,hy⟩)
  exact (card_erase_add_one bf).symm.le.trans (Nat.add_le_add_right bound 1)

end SplitProper
namespace SplitProper
open Finset SplitCredit SplitThree
variable {n : ℕ} {A B C D : Finset (Fin n)} {x y z : Fin n}
  {F G H : Finset (Finset (Fin n))}

lemma Path.ranks (f : Path A F) : F.image Finset.card ⊆ Icc 2 A.card ∧
    (F.image Finset.card).card = F.card := by
  constructor
  · intro k h
    obtain ⟨B,b,rfl⟩ := mem_image.mp h
    exact mem_Icc.mpr ⟨f.two B b,card_le_card (f.chain.1 _ b)⟩
  apply card_image_of_injOn
  intro B b D d e
  rcases f.chain.2 _ b _ d with s|s
  · exact eq_of_subset_of_card_le s e.ge
  exact (eq_of_subset_of_card_le s e.le).symm

lemma Path.bound (f : Path A F) : F.card + 1 ≤ A.card := by
  have t := card_le_card f.ranks.1
  rw [f.ranks.2,Nat.card_Icc] at t
  have := f.two _ f.top
  omega

lemma Path.cover (f : Path A F) (tf : Tall A F) : F.image Finset.card = Icc 2 A.card := by
  apply eq_of_subset_of_card_le f.ranks.1
  rw [f.ranks.2,Nat.card_Icc]
  unfold Tall at tf
  omega

lemma Path.lower (f : Path A F) : 1 ≤ F.card := card_pos.mpr ⟨A,f.top⟩

structure Test (A : Finset (Fin n)) (F G H : Finset (Finset (Fin n))) : Prop where
  f : Path A F
  g : Path A G
  h : Path A H
  o : Order A F G H
  s : Stop A F G H

lemma turn (h : Ahead F G H x y) : Ahead G H F x y := ⟨h.2.1,h.2.2,h.1⟩
lemma flip (h : Ahead F G H x y) : Ahead G F H x y := ⟨h.2.1,h.1,h.2.2⟩
lemma Test.rot (e : Test A F G H) : Test A G H F :=
  ⟨e.g,e.h,e.f,fun _ a _ b u v w => (e.o _ a _ b w u v).imp turn turn,
    fun _ a _ b _ c d s t => e.s _ a _ b _ c d (turn (turn s)) (turn (turn t))⟩
lemma Test.swap (e : Test A F G H) : Test A G F H :=
  ⟨e.g,e.f,e.h,fun _ a _ b u v w => (e.o _ a _ b v u w).imp flip flip,
    fun _ a _ b _ c d s t => e.s _ a _ b _ c d (flip s) (flip t)⟩

lemma step_up (hy : y ∈ A.erase x) (hz : z ∈ A.erase x)
    (h : Earlier (short F x) y z) : Earlier F y z := by
  obtain ⟨C,c,yc,zc⟩ := h
  obtain ⟨B,b,rfl⟩ := mem_image.mp (mem_filter.mp c).1
  exact ⟨B,b,(mem_erase.mp yc).2,fun m => zc (mem_erase.mpr ⟨(mem_erase.mp hz).1,m⟩)⟩

lemma step_down (hy : y ∈ A.erase x) (hz : z ∈ A.erase x)
    (s : Sep (short F x) y z) : Sep F y z := by
  obtain ⟨C,c,l|l⟩ := s
  · obtain ⟨B,b,u⟩ := step_up (F := F) hy hz ⟨C,c,l⟩
    exact ⟨B,b,.inl u⟩
  obtain ⟨B,b,u⟩ := step_up (F := F) hz hy ⟨C,c,l⟩
  exact ⟨B,b,.inr u⟩

lemma incompatible (f : Path A F) (u : Earlier F x y) (v : Earlier F y x) : False := by
  obtain ⟨B,b,xb,yb⟩ := u
  obtain ⟨C,c,yc,xc⟩ := v
  rcases f.chain.2 _ b _ c with t|t
  · exact xc (t xb)
  exact yb (t yc)

lemma direction (f : Path A F) (hy : y ∈ A.erase x) (hz : z ∈ A.erase x)
    (s : Sep (short F x) y z) (l : Earlier F y z) : Earlier (short F x) y z := by
  obtain ⟨C,c,u|u⟩ := s
  · exact ⟨C,c,u⟩
  exact (incompatible f l (step_up hz hy ⟨C,c,u⟩)).elim

lemma rev (s : Sep F y z) : Sep F z y := by
  obtain ⟨C,c,t|t⟩ := s
  · exact ⟨C,c,.inr t⟩
  exact ⟨C,c,.inl t⟩

lemma Test.restrict (e : Test A F G H) (ha : 3 ≤ A.card) (hx : x ∈ A) :
    Test (A.erase x) (short F x) (short G x) (short H x) := by
  refine ⟨e.f.shrink ha hx,e.g.shrink ha hx,e.h.shrink ha hx,?_,?_⟩
  · intro y hy z hz u v w
    rcases e.o _ (mem_of_mem_erase hy) _ (mem_of_mem_erase hz)
        (step_down hy hz u) (step_down hy hz v) (step_down hy hz w) with l|l
    · exact .inl ⟨direction e.f hy hz u l.1,direction e.g hy hz v l.2.1,direction e.h hy hz w l.2.2⟩
    exact .inr ⟨direction e.f hz hy (rev u) l.1,direction e.g hz hy (rev v) l.2.1,
      direction e.h hz hy (rev w) l.2.2⟩
  intro a ha' b hb c hc ab u v
  exact e.s _ (mem_of_mem_erase ha') _ (mem_of_mem_erase hb) _ (mem_of_mem_erase hc) ab
    ⟨step_up ha' hc u.1,step_up ha' hc u.2.1,step_up ha' hc u.2.2⟩
    ⟨step_up hb hc v.1,step_up hb hc v.2.1,step_up hb hc v.2.2⟩

end SplitProper
namespace SplitProper
open Finset SplitCredit SplitThree
variable {n : ℕ} {A B C D : Finset (Fin n)} {x y z : Fin n}
  {F G H : Finset (Finset (Fin n))}

/-- Outside the first pair, each label enters at a step of size one. -/
private lemma tall_separates (f : Path A F) (tf : Tall A F)
    (hd : D ∈ F) (ds : D.card = 2) (xa : x ∈ A) (xd : x ∉ D) (xy : x ≠ y) :
    Sep F x y := by
  obtain ⟨B,hb,minB⟩ := exists_min_image (F.filter (fun B => x ∈ B)) Finset.card
    ⟨A,mem_filter.mpr ⟨f.top,xa⟩⟩
  obtain ⟨bf,xb⟩ := mem_filter.mp hb
  by_cases yb : y ∈ B
  · have notSub : ¬B ⊆ D := fun sub => xd (sub xb)
    have lt := card_lt_card (show D ⊂ B from
      ⟨(f.chain.2 D hd B bf).resolve_right notSub,notSub⟩)
    have ba := card_le_card (f.chain.1 B bf)
    have rank : B.card - 1 ∈ F.image Finset.card := by
      rw [f.cover tf,mem_Icc]
      omega
    obtain ⟨C,hc,cs⟩ := mem_image.mp rank
    have cb : C ⊆ B := (f.chain.2 C hc B bf).resolve_right (fun s => by
      have := card_le_card s
      omega)
    have xc : x ∉ C := by
      intro m
      have := minB C (mem_filter.mpr ⟨hc,m⟩)
      omega
    have yc : y ∈ C := by
      by_contra miss
      have two : 1 < (B \ C).card := one_lt_card.mpr
        ⟨x,mem_sdiff.mpr ⟨xb,xc⟩,y,mem_sdiff.mpr ⟨yb,miss⟩,xy⟩
      rw [card_sdiff_of_subset cb] at two
      omega
    exact ⟨C,hc,Or.inr ⟨yc,xc⟩⟩
  exact ⟨B,bf,Or.inl ⟨xb,yb⟩⟩

private lemma initial_pair (ha : 4 ≤ A.card) (f : Path A F) (tf : Tall A F) :
    ∃ D ∈ F, D.card = 2 ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ∉ D ∨ y ∉ D → Sep F x y := by
  have rank : 2 ∈ F.image Finset.card := by rw [f.cover tf,mem_Icc]; omega
  obtain ⟨D,hd,ds⟩ := mem_image.mp rank
  refine ⟨D,hd,ds,?_⟩
  intro x xa y ya xy out
  rcases out with xd|yd
  · exact tall_separates f tf hd ds xa xd xy
  obtain ⟨B,hb,s⟩ := tall_separates f tf hd ds ya yd xy.symm
  exact ⟨B,hb,s.symm⟩

private lemma prior_closed (f : Path A F) (hd : D ∈ F) (e : Earlier F y x) (xd : x ∈ D) :
    y ∈ D := by
  obtain ⟨B,hb,yb,xb⟩ := e
  exact ((f.chain.2 B hb D hd).resolve_right (fun s => xb (s xd))) yb

private lemma pair_misses (hc : 2 ≤ C.card) (ds : D.card = 2) (xd : x ∈ D) (xc : x ∉ C) :
    ∃ y ∈ C, y ∉ D := by
  apply not_subset.mp
  intro s
  have eq := eq_of_subset_of_card_le s (by omega)
  exact xc (eq.symm.subset xd)

lemma long (ha : 4 ≤ A.card) (f : Path A F) (g : Path A G) (h : Path A H)
    (o : Order A F G H) (s : Stop A F G H) (tf : Tall A F) (tg : Tall A G) :
    H.card ≤ 1 := by
  obtain ⟨D,hd,ds,sd⟩ := initial_pair ha f tf
  obtain ⟨E,he,es,se⟩ := initial_pair ha g tg
  have all (C) (hc : C ∈ H) : C = A := by
    have ca := h.chain.1 C hc
    have cs := h.two C hc
    have prior (x) (xa : x ∈ A) (xc : x ∉ C) (y) (yc : y ∈ C)
        (d : x ∉ D ∨ y ∉ D) (e : x ∉ E ∨ y ∉ E) : Ahead F G H y x := by
      have ya := ca yc
      have xy := (ne_of_mem_of_not_mem yc xc).symm
      rcases o x xa y ya (sd x xa y ya xy d) (se x xa y ya xy e)
          ⟨C,hc,Or.inr ⟨yc,xc⟩⟩ with t|t
      · exact (xc (prior_closed h hc t.2.2 yc)).elim
      · exact t
    have both (x) (xa : x ∈ A) (xc : x ∉ C) : x ∈ D ∩ E := by
      by_cases xd : x ∈ D
      · refine mem_inter.mpr ⟨xd,?_⟩
        by_contra xe
        obtain ⟨y,yc,yd⟩ := pair_misses cs ds xd xc
        exact yd (prior_closed f hd (prior x xa xc y yc (.inr yd) (.inl xe)).1 xd)
      by_cases xe : x ∈ E
      · obtain ⟨y,yc,ye⟩ := pair_misses cs es xe xc
        exact (ye (prior_closed g he (prior x xa xc y yc (.inl xd) (.inr ye)).2.1 xe)).elim
      obtain ⟨y,yc,z,zc,yz⟩ := one_lt_card.mp cs
      exact (s y (ca yc) z (ca zc) x xa yz
        (prior x xa xc y yc (.inl xd) (.inl xe))
        (prior x xa xc z zc (.inl xd) (.inl xe))).elim
    by_contra ne
    obtain ⟨x,xa,xc⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨ca,ne⟩)
    have common := both x xa xc
    have sub : A ⊆ D ∪ E := by
      intro y ya
      by_cases yc : y ∈ C
      · by_contra out
        have yd : y ∉ D := fun m => out (mem_union_left _ m)
        have ye : y ∉ E := fun m => out (mem_union_right _ m)
        exact yd (prior_closed f hd (prior x xa xc y yc (.inr yd) (.inr ye)).1
          (mem_inter.mp common).1)
      exact mem_union_left _ (mem_inter.mp (both y ya yc)).1
    have le := card_le_card sub
    have pos := card_pos.mpr (show (D ∩ E).Nonempty from ⟨x,common⟩)
    have eq := card_union_add_card_inter D E
    omega
  by_contra! big
  obtain ⟨B,hb,C,hc,ne⟩ := one_lt_card.mp big
  exact ne ((all B hb).trans (all C hc).symm)

end SplitProper
namespace SplitProper
open Finset SplitCredit SplitThree
variable {n : ℕ} {A B C D : Finset (Fin n)} {x y z : Fin n}
  {F G H : Finset (Finset (Fin n))}

lemma Test.two (e : Test A F G H) (ha : 4 ≤ A.card) (tf : Tall A F) (tg : Tall A G) :
    H.card ≤ 1 := long ha e.f e.g e.h e.o e.s tf tg

lemma Test.base (e : Test A F G H) (ha : A.card = 4) :
    F.card + G.card + H.card + 1 ≤ 2*A.card := by
  have a := e.f.bound
  have b := e.g.bound
  have c := e.h.bound
  have u := e.two ha.ge
  have v := e.rot.two ha.ge
  have w := e.rot.rot.two ha.ge
  unfold Tall at u v w
  by_contra! h
  by_cases tf : A.card ≤ F.card+1
  · by_cases tg : A.card ≤ G.card+1
    · have := u tf tg; omega
    have := w (by omega) tf
    omega
  have := v (by omega) (by omega)
  omega

lemma Test.total (e : Test A F G H) (ha : 4 ≤ A.card) :
    F.card + G.card + H.card + 1 ≤ 2*A.card := by
  induction A using Finset.strongInductionOn generalizing F G H with
  | _ A ih =>
    by_cases m : A.card = 4
    · exact e.base m
    have step {R S T : Finset (Finset (Fin n))} (h : Test A R S T) (tf : ¬Tall A R) :
        R.card + S.card + T.card + 1 ≤ 2*A.card := by
      obtain ⟨B,b,D,db,sz,hx⟩ := h.f.gap tf
      obtain ⟨x,xd⟩ := card_pos.mp (show 0 < D.card by omega)
      have xa := h.f.chain.1 B b (db xd)
      have t := card_erase_of_mem xa
      have k := ih _ (erase_ssubset xa) (h.restrict (by omega) xa) (by omega)
      have a := h.f.stay xa (hx x xd)
      have b := h.g.loss xa
      have c := h.h.loss xa
      omega
    by_cases tf : Tall A F
    · by_cases tg : Tall A G
      · have u := e.two ha tf tg
        have a := e.f.bound
        have b := e.g.bound
        omega
      have := step e.rot tg
      omega
    exact step e tf

def Safe (F : Finset (Finset (Fin n))) (x : Fin n) :=
  ∀ B ∈ F, x ∈ B → 3 ≤ B.card ∧ B.erase x ∉ F

lemma Test.no_common (e : Test A F G H) (ha : 5 ≤ A.card)
    (eq : F.card + G.card + H.card + 1 = 2*A.card)
    (hx : x ∈ A) (u : Safe F x) (v : Safe G x) : False := by
  have k := card_erase_of_mem hx
  have m := (e.restrict (by omega) hx).total (by omega)
  have a := e.f.stay hx u
  have b := e.g.stay hx v
  have c := e.h.loss hx
  omega

end SplitProper
namespace SplitProper
open Finset SplitCredit SplitThree
variable {n : ℕ} {A B C D : Finset (Fin n)} {x y z : Fin n}
  {F G H : Finset (Finset (Fin n))}

lemma Path.safe_set (f : Path A F) (tf : ¬Tall A F) :
    ∃ D ⊆ A, 2 ≤ D.card ∧ ∀ x ∈ D, Safe F x := by
  obtain ⟨B,b,D,db,d,t⟩ := f.gap tf
  exact ⟨D,db.trans (f.chain.1 _ b),d,t⟩

lemma Path.simple (f : Path A F) (ha : 5 ≤ A.card) (sz : F.card = 2) :
    ∃ B ∈ F, B ≠ A ∧ ∀ x ∈ A, ¬Safe F x → (B.card = 2 ∧ x ∈ B) ∨ A.erase x = B := by
  have e : (F.erase A).card = 1 := by rw [card_erase_of_mem f.top,sz]
  obtain ⟨B,hB⟩ := card_eq_one.mp e
  have fb := mem_erase.mp (show B ∈ F.erase A by rw [hB]; simp)
  have whole : F = {A,B} := by
    rw [← insert_erase f.top,hB]
  refine ⟨B,fb.2,fb.1,?_⟩
  intro x xa bad
  by_contra h
  apply bad
  intro C c xc
  rw [whole] at c
  rcases mem_insert.mp c with ec|c
  · subst C
    refine ⟨by omega,?_⟩
    rw [whole,mem_insert,mem_singleton]
    rintro (eq|eq)
    · exact notMem_erase x A (eq.symm ▸ xc)
    exact h (.inr eq)
  have eq := mem_singleton.mp c
  subst C
  have t := f.two B fb.2
  have ne : B.card ≠ 2 := fun e => h (.inl ⟨e,xc⟩)
  refine ⟨by omega,?_⟩
  rw [whole,mem_insert,mem_singleton]
  rintro (e|e)
  · exact notMem_erase x B (e.symm ▸ xa)
  exact notMem_erase x B (e.symm ▸ xc)

lemma Path.no_double (f : Path A F) (m : ∀ C ∈ F, C.card ≠ 2) :
    ∃ D ⊆ A, 3 ≤ D.card ∧ ∀ x ∈ D, Safe F x := by
  obtain ⟨D,d,low⟩ := exists_min_image F Finset.card ⟨A,f.top⟩
  have le := f.two _ d
  have ne := m D d
  refine ⟨D,f.chain.1 _ d,by omega,?_⟩
  intro x xd C c xc
  have t := f.two _ c
  have n := m C c
  refine ⟨by omega,?_⟩
  intro miss
  have small : C.erase x ⊆ D := (f.chain.2 _ miss _ d).resolve_right
    (fun h => notMem_erase _ _ (h xd))
  have eq := eq_of_subset_of_card_le small (low _ miss)
  exact notMem_erase x C (eq.symm ▸ xd)

lemma Test.one (e : Test A F G H) (ha : 5 ≤ A.card)
    (eq : F.card + G.card + H.card + 1 = 2*A.card)
    (tf : Tall A F) (tg : ¬Tall A G) (two : H.card = 2) : False := by
  obtain ⟨B,b,_,why⟩ := e.h.simple ha two
  have ba := e.h.chain.1 B b
  have loc (x) (xa : x ∈ A) (u : Safe G x) : (B.card = 2 ∧ x ∈ B) ∨ A.erase x = B :=
    why x xa (fun v => e.rot.no_common ha (by omega) xa u v)
  obtain ⟨U,ua,sz,t⟩ := e.g.safe_set tg
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp sz
  have bs : B.card = 2 := by
    by_contra ne
    have ex := (loc _ (ua hx) (t _ hx)).resolve_left fun l => ne l.1
    have ey := (loc _ (ua hy) (t _ hy)).resolve_left fun l => ne l.1
    have v : x ∈ A.erase y := mem_erase.mpr ⟨xy,ua hx⟩
    rw [ey,← ex] at v
    exact notMem_erase _ _ v
  have sit (z) (za : z ∈ A) (u : Safe G z) : z ∈ B := by
    rcases loc z za u with r|r
    · exact r.2
    have l := card_erase_of_mem za
    rw [r] at l
    omega
  have all : U = B := eq_of_subset_of_card_le (fun _ h => sit _ (ua h) (t _ h)) (by omega)
  subst U
  obtain ⟨C,c,cs⟩ : ∃ C ∈ G, C.card = 2 := by
    by_contra! no
    obtain ⟨D,da,m,l⟩ := e.g.no_double no
    have sub : D ⊆ B := fun _ h => sit _ (da h) (l _ h)
    have := card_le_card sub
    omega
  have dis : Disjoint B C := by
    refine disjoint_left.mpr ?_
    intro z zb zc
    have := (t z zb C c zc).1
    omega
  obtain ⟨D,d,ds,sep⟩ := initial_pair (by omega) e.f tf
  have no : ¬ B ⊆ D ∨ ¬ C ⊆ D := by
    by_contra! k
    have := card_le_card (union_subset k.1 k.2)
    rw [card_union_of_disjoint dis] at this
    omega
  have cross {u v} (ub : u ∈ B) (vc : v ∈ C) (outside : u ∉ D ∨ v ∉ D) : False := by
    have cu := disjoint_left.mp dis ub
    have bv := disjoint_left.mp dis.symm vc
    have va := e.g.chain.1 _ c vc
    have s := sep _ (ba ub) _ va (ne_of_mem_of_not_mem ub bv) outside
    rcases e.o _ (ba ub) _ va s ⟨C,c,.inr ⟨vc,cu⟩⟩ ⟨B,b,.inl ⟨ub,bv⟩⟩ with l|l
    · exact incompatible e.g l.2.1 ⟨C,c,vc,cu⟩
    exact incompatible e.h l.2.2 ⟨B,b,ub,bv⟩
  obtain ⟨v,vc⟩ := card_pos.mp (show 0 < C.card by omega)
  rcases no with l|l
  · obtain ⟨z,zb,no⟩ := not_subset.mp l
    exact cross zb vc (.inl no)
  obtain ⟨z,zc,no⟩ := not_subset.mp l
  exact cross hx zc (.inr no)

end SplitProper
namespace SplitProper
open Finset SplitCredit SplitThree
variable {n : ℕ} {A B C D : Finset (Fin n)} {x y z : Fin n}
  {F G H : Finset (Finset (Fin n))}

lemma Test.not_two (e : Test A F G H) (ha : 5 ≤ A.card)
    (eq : F.card + G.card + H.card + 1 = 2*A.card) : H.card ≠ 2 := by
  intro h
  have a := e.f.bound
  have b := e.g.bound
  by_cases tf : Tall A F
  · apply e.one ha eq tf _ h
    unfold Tall at *
    omega
  apply e.swap.one ha (by omega) _ tf h
  unfold Tall at *
  omega

lemma Test.five (e : Test A F G H) (ha : A.card = 5)
    (eq : F.card + G.card + H.card + 1 = 2*A.card)
    (a : 3 ≤ F.card) (b : 3 ≤ G.card) (c : 3 ≤ H.card) : False := by
  obtain ⟨U,ua,us,up⟩ := e.f.safe_set (by unfold Tall; omega)
  obtain ⟨V,va,vs,vp⟩ := e.g.safe_set (by unfold Tall; omega)
  obtain ⟨W,wa,ws,wp⟩ := e.h.safe_set (by unfold Tall; omega)
  have uv : Disjoint U V := disjoint_left.mpr
    fun x u v => e.no_common ha.ge eq (ua u) (up x u) (vp x v)
  have vw : Disjoint V W := disjoint_left.mpr
    fun x v w => e.rot.no_common ha.ge (by omega) (va v) (vp x v) (wp x w)
  have wu : Disjoint W U := disjoint_left.mpr
    fun x w u => e.rot.rot.no_common ha.ge (by omega) (wa w) (wp x w) (up x u)
  have t := card_le_card (union_subset (union_subset ua va) wa)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨wu.symm,vw⟩),
    card_union_of_disjoint uv] at t
  omega

lemma Test.equality (e : Test A F G H) (ha : 5 ≤ A.card)
    (eq : F.card + G.card + H.card + 1 = 2*A.card)
    (u : 2 ≤ F.card) (v : 2 ≤ G.card) (w : 2 ≤ H.card) : False := by
  induction A using Finset.strongInductionOn generalizing F G H with
  | _ A ih =>
    have a : 3 ≤ F.card := lt_of_le_of_ne u (e.rot.not_two ha (by omega)).symm
    have b : 3 ≤ G.card := lt_of_le_of_ne v (e.rot.rot.not_two ha (by omega)).symm
    have c : 3 ≤ H.card := lt_of_le_of_ne w (e.not_two ha eq).symm
    by_cases m : A.card = 5
    · exact e.five m eq a b c
    have step {R S T : Finset (Finset (Fin n))} (h : Test A R S T)
        (e' : R.card + S.card + T.card + 1 = 2*A.card)
        (r : 3 ≤ R.card) (s : 3 ≤ S.card) (t : 3 ≤ T.card) (tf : ¬Tall A R) : False := by
      obtain ⟨D,da,d,good⟩ := h.f.safe_set tf
      obtain ⟨x,xd⟩ := card_pos.mp (show 0 < D.card by omega)
      have xa := da xd
      have hx := card_erase_of_mem xa
      have sub := h.restrict (by omega) xa
      have len := sub.total (by omega)
      have l := h.f.stay xa (good x xd)
      have k := h.g.loss xa
      have j := h.h.loss xa
      exact ih _ (erase_ssubset xa) sub (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases tf : Tall A F
    · by_cases tg : Tall A G
      · have := e.two (by omega) tf tg
        omega
      exact step e.rot (by omega) b c a tg
    exact step e eq a b c tf

end SplitProper
namespace SplitProper
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitThree SplitCredit
variable {n : ℕ} {S : Finset (Finset (Fin n))} {i j p q r a b c x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

noncomputable def path (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (i t : Fin n) :=
  insert A ((Cards S A P i t).image (fun W => W ∩ A))

lemma path_info (f : Data S A P K) (hi : i ∈ (A ∪ P)ᶜ)
    (per : ∀ V : Finset (Fin n), V.card ≤ 2 → Side S V) (hp : p ∈ P) :
    Path A (path S A P i p) ∧ (path S A P i p).card = (Cards S A P i p).card + 1 ∧
    ∀ B ∈ path S A P i p, Lift S A P i p B := by
  have lift (B) (h : B ∈ path S A P i p) : Lift S A P i p B := by
    apply family_lift f hi per hp
    rcases mem_insert.mp h with e|e
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_union_left _ e)
  have size (W) (h : W ∈ (Cards S A P i p).image (fun V => V ∩ A)) :
      2 ≤ W.card ∧ W.card < A.card := by
    obtain ⟨V,v,rfl⟩ := mem_image.mp h
    exact (parts f hi v).2
  have inj : ((Cards S A P i p).image (fun V => V ∩ A)).card = (Cards S A P i p).card := by
    apply card_image_of_injOn
    intro U hu V hv e
    obtain ⟨u,t⟩ := mem_filter.mp hu
    obtain ⟨v,z⟩ := mem_filter.mp hv
    change U ∩ A = V ∩ A at e
    rw [← inter_eq_left.mpr (SplitCredit.sub u),← inter_eq_left.mpr (SplitCredit.sub v),
      inter_union_distrib_left,inter_union_distrib_left,e,t,z]
  refine ⟨⟨⟨fun B b => (lift _ b).1.choose_spec.1.sub,?_⟩,mem_insert_self _ _,?_⟩,?_,lift⟩
  · intro B b C c
    obtain ⟨U,u,iu⟩ := (lift _ b).1
    obtain ⟨V,v,iv⟩ := (lift _ c).1
    exact u.nestA v f.fan f.ok hi iu iv
  · intro B h
    rcases mem_insert.mp h with e|e
    · rw [e]; exact le_trans (by decide) f.ha
    exact (size _ e).1
  rw [path,card_insert_of_notMem (fun v => lt_irrefl _ (size _ v).2),inj]

end SplitProper

theorem two_weakly_compatible_proper_fan_bound {n : ℕ} {S : Finset (Finset (Fin n))}
    {A P : Finset (Fin n)} {i : Fin n}
    (fan : OP2807.Bridge.Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (hk : 3 ≤ (A ∪ P)ᶜ.card) (hi : i ∈ (A ∪ P)ᶜ)
    (per : ∀ V : Finset (Fin n), V.card ≤ 2 → OP2807.Bridge.Side S V) :
    (SplitAccount.lastFace S A P i).card ≤ 2*(A.card-2) ∧
    (5 ≤ A.card → (SplitAccount.lastFace S A P i).card = 2*(A.card-2) →
      ∃ t ∈ P, (SplitCredit.Cards S A P i t).card = 0) := by
  classical
  open Finset SplitCredit SplitThree SplitAccount SplitProper in
    obtain ⟨K,ka,ks⟩ := exists_subset_card_eq (show 2 ≤ A.card by omega)
    have f : Data S A P K := ⟨fan,ok,ha,hk,ka,ks⟩
    obtain ⟨p,q,r,pq,pr,qr,e⟩ := card_eq_three.mp fan.1
    have hp : p ∈ P := by rw [e]; simp
    have hq : q ∈ P := by rw [e]; simp
    have hr : r ∈ P := by rw [e]; simp
    obtain ⟨u,up,lp⟩ := path_info f hi per hp
    obtain ⟨v,vq,lq⟩ := path_info f hi per hq
    obtain ⟨w,wr,lr⟩ := path_info f hi per hr
    have z : Test A (path S A P i p) (path S A P i q) (path S A P i r) := by
      refine ⟨u,v,w,?_,?_⟩
      · intro x hu y hy s t l
        rcases credit_choice s with a|a <;> rcases credit_choice t with b|b <;>
          rcases credit_choice l with c|c
        · exact Or.inl ⟨a,b,c⟩
        · exact (credit_conflict f hi hp hq hr pq pr qr lp lq lr hu hy a b c).elim
        · exact (credit_conflict f hi hr hp hq pr.symm qr.symm pq lr lp lq hu hy c a b).elim
        · exact (credit_conflict f hi hq hr hp qr pq.symm pr.symm lq lr lp hy hu b c a).elim
        · exact (credit_conflict f hi hq hr hp qr pq.symm pr.symm lq lr lp hu hy b c a).elim
        · exact (credit_conflict f hi hr hp hq pr.symm qr.symm pq lr lp lq hy hu c a b).elim
        · exact (credit_conflict f hi hp hq hr pq pr qr lp lq lr hy hu a b c).elim
        · exact Or.inr ⟨a,b,c⟩
      exact fun _ a _ b _ c => credit_block f hi hp hq hr pq pr qr u.chain v.chain w.chain lp lq lr a b c
    have len := three (R := lastFace S A P i) (fun W h => by
      obtain ⟨t,ht,tag,_⟩ := lifts f hi (notMem_erase _ _) (erase_subset i _) h
      exact ⟨t,ht,tag⟩) e pq pr qr
    unfold Cards at up vq wr
    refine ⟨by have := z.total ha; omega,?_⟩
    intro large tight
    by_contra! all
    have a := all p hp
    have b := all q hq
    have c := all r hr
    unfold Cards at a b c
    exact z.equality large (by omega) (by omega) (by omega) (by omega)
