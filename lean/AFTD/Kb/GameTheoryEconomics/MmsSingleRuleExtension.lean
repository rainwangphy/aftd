import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsThreeAveragedProjection
import AFTD.Kb.GameTheoryEconomics.MmsThreeLabelExtension
import AFTD.Kb.GameTheoryEconomics.MmsProjectionTwoException
import AFTD.Kb.GameTheoryEconomics.MmsThreeDistinctFailureBound
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.Tcs.V

/-!
# mms_single_rule_extension

Topic: fair_division   Node: f0dffb0902d2

Provenance: original. Related work: OP-4106, session 6 of subadditive_half_mms. Compare arXiv:2612.31277 §4 and arXiv:2502.05141 Theorem 3 on the three-agent existence guarantee. Experiments 76520,76521,76526,76527 led to the argument in state/campaigns/subadditive_half_mms/one_label.md. Uses least supports and disjoint pair packings from mms_three_averaged_projection.

Fix a type α of goods with decidable equality, an integer n ≥ 4, and two families C and D of n finite subsets of α each. Each family separately is pairwise disjoint. For j in Fin n let U j and V j be monotone self-dual rules on C j and D j respectively. Let Z be any finite subset of α with a monotone self-dual rule W on Z. No containment between Z and the C or D classes is required. All rules take arbitrary finite subsets of α as inputs. Let F and B be finite sets of label pairs. A pair (j,k) belongs to F exactly when some disjoint S,T win for U j,V k respectively. It belongs to B exactly when it belongs to F and there are no pairwise disjoint S,T,L winning for U j,V k,W respectively. Then n|B| ≤ 2|F|.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace MmsSolo
open Finset Classical MmsAvg MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {x y z u v w a b c p q r i j k l : MmsAvg.V α} {X Y : Finset (MmsAvg.V α)}

structure Edge (X Y : Finset (MmsAvg.V α)) (z x y : MmsAvg.V α) : Prop where
  sx : Sep X
  sy : Sep Y
  mx : x ∈ X
  my : y ∈ Y
  ne : x ≠ y
  fail : Fail x y z

lemma Edge.rev (e : Edge X Y z x y) : Edge Y X z y x :=
  ⟨e.sy,e.sx,e.my,e.mx,e.ne.symm,e.fail.rev⟩
lemma Edge.dx (e : Edge X Y z x y) (f : Edge X Y z u v) (n : x ≠ u) : Apart x u :=
  e.sx e.mx f.mx n
lemma Edge.dy (e : Edge X Y z x y) (f : Edge X Y z u v) (n : y ≠ v) : Apart y v :=
  e.sy e.my f.my n

def N (x y v : MmsAvg.V α) :=
  ∀ ⦃S T : Finset α⦄, x.val.W S → y.val.W T → Disjoint S T → ¬Disjoint S v.val.C

lemma Edge.cross (e : Edge X Y z x y) (f : Edge X Y z u v) (a : x ≠ u) (b : y ≠ v) :
    N x y v ∨ N u v y := by
  by_contra! h
  unfold N at h
  push Not at h
  obtain ⟨⟨A,B,wa,wb,ab,av⟩,⟨C,D,wc,wd,cd,cy⟩⟩ := h
  have loc {t : MmsAvg.V α} {S} (w : t.val.W S) := (mms_self_dual_local t.val.dual _).mpr w
  apply clash _ (e.fail.need (loc wa) (loc wb) (ab.mono inter_subset_right inter_subset_right))
    (f.fail.need (loc wc) (loc wd) (cd.mono inter_subset_right inter_subset_right))
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨(e.dx f a).mono inter_subset_left inter_subset_left,
    av.mono inter_subset_right inter_subset_left⟩,cy.symm.mono inter_subset_left inter_subset_right,
    (e.dy f b).mono inter_subset_left inter_subset_left⟩

lemma N.region (h : N x y v) : x.val.W (y.val.C ∪ v.val.C) := by
  by_contra m
  exact h (rest _ m) (full y) ((off _ _).mono_right subset_union_left)
    ((off _ _).mono_right subset_union_right)

lemma N.high (h : N x y v) (p : N x y w) (d : Apart v w) : ToC y x := by
  by_contra g
  have u : ToC x v := by
    by_contra n
    exact h (rest x.val n) (rest y.val g) ((off _ _).symm.mono_left sdiff_subset) (off _ _)
  exact p ((mms_self_dual_local x.val.dual _).mpr u) (rest y.val g)
    ((off _ _).symm.mono_left inter_subset_left) (d.mono_left inter_subset_right)

lemma N.exclude (h : N x y v) (d : Apart w y) (g : Apart w v) : ¬ToC x w :=
  fun q => clash _ q h.region (disjoint_union_right.mpr ⟨d,g⟩)

lemma alt (e : x ≠ y) (d : Apart x u) (g : Apart y v)
    (a : N x y v) (b : N y x u) :
    ∃ S T, x.val.W S ∧ y.val.W T ∧ Disjoint S T ∧ S ⊆ x.val.C ∧ T ⊆ y.val.C ∧
      S ⊆ y.val.C ∪ v.val.C ∧ T ⊆ x.val.C ∪ u.val.C := by
  obtain ⟨A,B,l,r,j,k,f⟩ := both e
  have s : x.val.W ((y.val.C \ A) ∪ v.val.C) := by
    by_contra h
    exact a (rest _ h) r ((off _ _).mono_right fun i m =>
      mem_union_left _ (mem_sdiff.mpr ⟨k m,fun hi => disjoint_left.mp f hi m⟩))
      ((off _ _).mono_right subset_union_right)
  have t : y.val.W (A ∪ u.val.C) := by
    by_contra h
    exact b (rest _ h) l ((off _ _).mono_right subset_union_left)
      ((off _ _).mono_right subset_union_right)
  have p := (mms_self_dual_local x.val.dual _).mpr s
  have q := (mms_self_dual_local y.val.dual _).mpr t
  refine ⟨_,_,p,q,?_,inter_subset_left,inter_subset_left,
    inter_subset_right.trans (union_subset (sdiff_subset.trans subset_union_left) subset_union_right),?_⟩
  · apply disjoint_left.mpr
    intro i m n
    obtain ⟨mx,ms⟩ := mem_inter.mp m
    obtain ⟨my,mt⟩ := mem_inter.mp n
    have mv : i ∉ v.val.C := disjoint_left.mp g my
    have mu : i ∉ u.val.C := disjoint_left.mp d mx
    simp only [mem_sdiff,mem_union] at ms mt
    tauto
  exact inter_subset_right.trans (union_subset (j.trans subset_union_left) subset_union_right)

lemma N.unique (e : x ≠ y) (a : N x y v) (b : N y x u) (c : N x y w)
    (d : Apart x u) (g : Apart y v) (p : Apart y w) (q : Apart v w) : False := by
  obtain ⟨_,_,s,t,h,_,_,i,_⟩ := alt e d g a b
  exact c s t h ((disjoint_union_left.mpr ⟨p,q⟩).mono_left i)

lemma Edge.cover (e : Edge X Y z x y) (f : Edge X Y z i j)
    (m : u ∈ X) (n : v ∈ Y) (dx : x ≠ u) (dy : y ≠ v)
    (a : N x y v) (b : N y x u) : i=x ∨ i=u ∨ j=y ∨ j=v := by
  by_contra! p
  obtain ⟨A,B,s,t,h,ca,cb,ar,br⟩ := alt e.ne (e.sx e.mx m dx) (e.sy e.my n dy) a b
  obtain ⟨C,D,g,l,cc,cd,k⟩ := both f.ne
  apply clash _ (e.fail.need s t h) (f.fail.need g l k)
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨(f.dx e p.1).symm.mono ca cc,(disjoint_union_left.mpr
      ⟨(f.dy e p.2.2.1).symm,e.sy n f.my p.2.2.2.symm⟩).mono ar cd⟩,
    (disjoint_union_left.mpr ⟨(f.dx e p.1).symm,e.sx m f.mx p.2.1.symm⟩).mono br cc,
    (f.dy e p.2.2.1).symm.mono cb cd⟩
end
end MmsSolo

namespace MmsSolo
open Finset Classical MmsAvg MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {x y z u v w a b c p q r i j k l : MmsAvg.V α} {X Y : Finset (MmsAvg.V α)}

def pairs (X Y : Finset (MmsAvg.V α)) (z : MmsAvg.V α) := (X ×ˢ Y).filter
    fun t => Edge X Y z t.1 t.2

lemma ep : (x,y) ∈ pairs X Y z ↔ Edge X Y z x y :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_product.mpr ⟨h.mx,h.my⟩,h⟩⟩
lemma rev_size (X Y : Finset (MmsAvg.V α)) (z : MmsAvg.V α) :
    (pairs X Y z).card = (pairs Y X z).card := by
  refine card_bij (fun t _ => t.swap) ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
  · rintro ⟨x,y⟩ m
    exact ep.mpr (ep.mp m).rev
  rintro ⟨x,y⟩ m
  exact ⟨(y,x),ep.mpr (ep.mp m).rev,rfl⟩

def Limit (X Y : Finset (MmsAvg.V α)) (z : MmsAvg.V α) :=
  (pairs X Y z).card + 1 ≤ X.card + Y.card ∧
  (2 * (X ∩ Y).card > X.card → (pairs X Y z).card + 2 ≤ X.card + Y.card)

lemma Limit.rev (e : X.card = Y.card) (l : Limit Y X z) : Limit X Y z := by
  unfold Limit at *
  rw [rev_size,inter_comm,e]
  rw [e] at l
  exact l

structure Trio (X Y : Finset (MmsAvg.V α)) (z a p b q c r : MmsAvg.V α) : Prop where
  f : Edge X Y z a p
  g : Edge X Y z b q
  h : Edge X Y z c r
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  pq : p ≠ q
  pr : p ≠ r
  qr : q ≠ r

namespace Trio
variable (s : Trio X Y z a p b q c r)
include s

lemma rev : Trio Y X z p a q b r c :=
  ⟨s.f.rev,s.g.rev,s.h.rev,s.pq,s.pr,s.qr,s.ab,s.ac,s.bc⟩
lemma swap : Trio X Y z a p c r b q :=
  ⟨s.f,s.h,s.g,s.ac,s.ab,s.bc.symm,s.pr,s.pq,s.qr.symm⟩
lemma rot : Trio X Y z b q c r a p :=
  ⟨s.g,s.h,s.f,s.bc,s.ab.symm,s.ac.symm,s.qr,s.pq.symm,s.pr.symm⟩
lemma noOther (m : N p a b) (n : N p a c) (k : N a p q) : False :=
  N.unique s.f.ne.symm m k n (s.f.dy s.g s.pq) (s.f.dx s.g s.ab)
    (s.f.dx s.h s.ac) (s.g.dx s.h s.bc)

lemma mixed (j : N a p q) (k : N p a b) : False := by
  have u := s.f.cover s.h s.g.mx s.g.my s.ab s.pq j k
  rcases u with u|u|u|u
  · exact s.ac u.symm
  · exact s.bc u.symm
  · exact s.pr u.symm
  exact s.qr u.symm

end Trio
end
end MmsSolo

namespace MmsSolo
open Finset Classical MmsAvg MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {x y z u v w a b c p q r i j k l : MmsAvg.V α} {X Y : Finset (MmsAvg.V α)}

structure Fan (X Y : Finset (MmsAvg.V α)) (z a p b q c r : MmsAvg.V α) : Prop
    extends Trio X Y z a p b q c r where
  fb : N p a b
  fc : N p a c
  gp : N b q p
  gr : N b q r

def HasFan (X Y : Finset (MmsAvg.V α)) (z : MmsAvg.V α) := ∃ a p b q c r, Fan X Y z a p b q c r
lemma Fan.rev (s : Fan X Y z a p b q c r) : Fan Y X z q b p a r c :=
  ⟨s.toTrio.rev.rot.swap,s.gp,s.gr,s.fb,s.fc⟩
lemma HasFan.rev (m : HasFan X Y z) : HasFan Y X z := by
  obtain ⟨_,_,_,_,_,_,s⟩ := m
  exact ⟨_,_,_,_,_,_,s.rev⟩

namespace Trio
variable (s : Trio X Y z a p b q c r)
include s
lemma makeFan (m : N p a b) (n : N p a c) : HasFan X Y z := by
  have u := (s.f.cross s.g s.ab s.pq).resolve_left (s.noOther m n)
  have v := (s.f.cross s.h s.ac s.pr).resolve_left (s.swap.noOther n m)
  rcases s.g.cross s.h s.bc s.qr with w | w
  · exact ⟨_,_,_,_,_,_,s,m,n,u,w⟩
  exact ⟨_,_,_,_,_,_,s.swap,n,m,v,w⟩

lemma cycleLimit (no : ¬HasFan X Y z) (one : N a p q)
    (nx : 4 ≤ X.card) (ny : 4 ≤ Y.card) : Limit X Y z := by
  have two := (s.f.rev.cross s.g.rev s.pq s.ab).resolve_left (s.mixed one)
  have three := (s.g.rev.cross s.h.rev s.qr s.bc).resolve_left
    (fun h => no (s.rot.swap.makeFan two h))
  have four := (s.h.rev.cross s.f.rev s.pr.symm s.ac.symm).resolve_left
    (fun h => no (s.rot.rot.swap.makeFan three h))
  have five := (s.g.cross s.h s.bc s.qr).resolve_right
    (fun h => s.rot.rot.swap.mixed h three)
  have six := (s.f.cross s.h s.ac s.pr).resolve_left
    (fun h => s.swap.mixed h four)
  let A : Finset (MmsAvg.V α × MmsAvg.V α) := {(a,p),(b,q),(c,r),(a,r),(b,p),(c,q)}
  have sub : pairs X Y z ⊆ A := by
    rintro ⟨i,j⟩ m
    have t := ep.mp m
    have u := s.f.cover t s.h.mx s.g.my s.ac s.pq one four
    have v := s.g.cover t s.f.mx s.h.my s.ab.symm s.qr five two
    have w := s.h.cover t s.g.mx s.f.my s.bc.symm s.pr.symm six three
    have ab := s.ab
    have ac := s.ac
    have bc := s.bc
    have pq := s.pq
    have pr := s.pr
    have qr := s.qr
    simp only [A,mem_insert,mem_singleton,Prod.mk.injEq]
    grind
  have le : A.card ≤ 6 := by
    simp [A,s.ab,s.ac,s.bc,s.pq,s.pr,s.qr,s.ab.symm,s.ac.symm,s.bc.symm,s.pq.symm,s.pr.symm,s.qr.symm]
  have := card_le_card sub
  unfold Limit
  omega

lemma small (no : ¬HasFan X Y z) (nx : 4 ≤ X.card) (ny : 4 ≤ Y.card) : Limit X Y z := by
  rcases s.f.cross s.g s.ab s.pq with h | h
  · exact s.cycleLimit no h nx ny
  exact s.rot.swap.cycleLimit no h nx ny

end Trio
end
end MmsSolo

namespace MmsSolo
open Finset Classical MmsAvg MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {x y z u v w a b c p q r i j k l : MmsAvg.V α} {X Y : Finset (MmsAvg.V α)}

namespace Fan
variable (s : Fan X Y z a p b q c r)
include s
lemma ap : ToC a p := s.fb.high s.fc (s.g.dx s.h s.bc)
lemma noP (n : v ∈ Y) (l : p ≠ v) (m : N a p v) : False :=
  N.unique s.f.ne.symm s.fb m s.fc (s.f.sy s.f.my n l)
    (s.f.dx s.g s.ab) (s.f.dx s.h s.ac) (s.g.dx s.h s.bc)
lemma touch (t : Edge X Y z i j) (e : a ≠ i) (h : p ≠ j) : N i j p :=
  (s.f.cross t e h).resolve_left (s.noP t.my h)
lemma arms (t : Edge X Y z i j) : i=c ∨ i=b ∨ j=r ∨ j=p :=
  s.h.cover t s.g.mx s.f.my s.bc.symm s.pr.symm (s.touch s.h s.ac s.pr)
    (s.rev.touch s.h.rev s.qr s.bc)

lemma incompatible (t : Edge X Y z a r) (w : Edge X Y z c q) : False := by
  have m := s.touch w s.ac s.pq
  have n := (t.cross w s.ac s.qr.symm).resolve_left (fun h =>
    h.exclude (s.f.dy s.h s.pr) (s.f.dy s.g s.pq) s.ap)
  exact no_two s.rev.ap (m.high n (s.f.dy s.h s.pr)) (s.g.dx s.h s.bc)

def outside3 (x a b c : MmsAvg.V α) := x ≠ a ∧ x ≠ b ∧ x ≠ c

lemma extra (t : Edge X Y z i j) (e : outside3 i a b c) : j=r ∧ N p a i := by
  obtain ⟨ia,ib,ic⟩ := e
  have jr : j=r := by
    rcases s.arms t with h|h|h|h
    · contradiction
    · contradiction
    · exact h
    subst j
    have m := s.rev.touch t.rev s.pq.symm ib.symm
    apply False.elim
    apply clash _ m.region s.fc.region
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨t.dx s.f ia,t.dx s.h ic⟩,s.f.dx s.g s.ab |>.symm,s.g.dx s.h s.bc⟩
  subst j
  have u := s.touch t ia.symm s.pr
  have v := s.rev.touch t.rev s.qr ib.symm
  refine ⟨rfl,(s.f.rev.cross t.rev s.pr ia.symm).resolve_right fun w => ?_⟩
  exact N.unique t.ne.symm v u w (s.f.dy s.h s.pr).symm (t.dx s.g ib)
    (t.dx s.f ia) (s.f.dx s.g s.ab).symm

lemma prune (t : Edge X Y z i j) (e : outside3 i a b c) (w : Edge X Y z c p) : False := by
  have g := (s.extra t e).2
  have h := s.rev.touch w.rev s.pq.symm s.bc
  apply clash _ h.region g.region
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨s.h.dx s.f s.ac.symm,s.h.dx t e.2.2.symm⟩,
    s.g.dx s.f s.ab.symm,s.g.dx t e.2.1.symm⟩

lemma uncommon (t : Edge X Y z i j) : i ∉ Y := by
  intro m
  have ne : i ≠ p := by
    intro h
    subst i
    exact (offC (s.f.dx t s.f.ne)) s.ap
  have ax := s.f.sy s.f.my m ne.symm
  by_cases u : i=a
  · subst i
    exact offC ax.symm s.ap
  have dis : Disjoint p.val.C i.val.C := ax
  obtain ⟨A,B,g,h,_,d,k⟩ := both s.f.ne
  have need : N p a i := by
    by_cases l : i=b
    · subst i; exact s.fb
    by_cases w : i=c
    · subst i; exact s.fc
    exact (s.extra t ⟨u,l,w⟩).2
  exact need h g k.symm (dis.mono_left d)

end Fan
end
end MmsSolo

namespace MmsSolo
open Finset Classical MmsAvg MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {x y z u v w a b c p q r i j k l : MmsAvg.V α} {X Y : Finset (MmsAvg.V α)}

namespace Fan
def wing (X Y : Finset (MmsAvg.V α)) (z a p b c r : MmsAvg.V α) :=
  (pairs X Y z).filter fun t => t=(c,p) ∨ (outside3 t.1 a b c ∧ t.2=r)

variable (s : Fan X Y z a p b q c r)
include s
lemma wing_le : (wing X Y z a p b c r).card ≤ max 1 ((X \ Y).card-3) := by
  by_cases d : Edge X Y z c p
  · refine le_trans (card_le_one.mpr ?_) (le_max_left _ _)
    have only (t) (m : t ∈ wing X Y z a p b c r) : t=(c,p) := by
      obtain ⟨i,j⟩ := t
      obtain ⟨w,h|h⟩ := mem_filter.mp m
      · exact h
      exact (s.prune (ep.mp w) h.1 d).elim
    exact fun i u j v => (only i u).trans (only j v).symm
  have small : ({a,b,c} : Finset (MmsAvg.V α)) ⊆ X \ Y := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_sdiff]
    exact ⟨⟨s.f.mx,s.uncommon s.f⟩,⟨s.g.mx,s.uncommon s.g⟩,s.h.mx,s.uncommon s.h⟩
  have u : wing X Y z a p b c r ⊆ ((X \ Y) \ {a,b,c}).image (fun i => (i,r)) := by
    rintro ⟨i,j⟩ m
    obtain ⟨v,h|h⟩ := mem_filter.mp m
    · exact (d (ep.mp (h ▸ v))).elim
    obtain ⟨⟨i1,i2,i3⟩,j1⟩ := h
    have g := ep.mp v
    refine mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨g.mx,s.uncommon g⟩,?_⟩,?_⟩
    · simp [i1,i2,i3]
    exact Prod.ext rfl j1.symm
  apply (card_le_card u).trans
  apply card_image_le.trans
  rw [card_sdiff_of_subset small,show ({a,b,c} : Finset (MmsAvg.V α)).card = 3 by
    simp [s.ab,s.ac,s.bc]]
  exact le_max_right _ _

lemma limit (n : 4 ≤ X.card) (e : X.card=Y.card) : Limit X Y z := by
  let t := if Edge X Y z a r then (a,r) else (c,q)
  let A : Finset (MmsAvg.V α × MmsAvg.V α) := {(a,p),(b,q),(c,r),(b,p),t}
  let U := wing X Y z a p b c r
  let W := wing Y X z q b p r c
  have sub : pairs X Y z ⊆ A ∪ U ∪ W.image Prod.swap := by
    rintro ⟨i,j⟩ m
    have g := ep.mp m
    by_cases h : outside3 i a b c
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨m,Or.inr ⟨h,(s.extra g h).1⟩⟩))
    by_cases k : outside3 j q p r
    · exact mem_union_right _ (mem_image.mpr ⟨(j,i),mem_filter.mpr
        ⟨ep.mpr g.rev,Or.inr ⟨k,(s.rev.extra g.rev k).1⟩⟩,rfl⟩)
    by_cases l : (i,j)=(c,p)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨m,Or.inl l⟩))
    by_cases y : (j,i)=(r,b)
    · exact mem_union_right _ (mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨ep.mpr g.rev,Or.inl y⟩,rfl⟩)
    refine mem_union_left _ (mem_union_left _ ?_)
    have o := s.arms g
    have w := s.incompatible
    simp only [A,t,mem_insert,mem_singleton]
    unfold outside3 at h k
    split <;> grind
  have b1 : A.card ≤ 5 := by
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    simp
  have b2 : U.card ≤ max 1 ((X \ Y).card-3) := s.wing_le
  have b3 : (W.image Prod.swap).card ≤ max 1 ((Y \ X).card-3) := card_image_le.trans s.rev.wing_le
  have eq := equal_diff e
  have b4 := (card_le_card sub).trans (card_union_le _ _)
  have b5 := card_union_le A U
  have d := card_sdiff_add_card_inter X Y
  have g : 3 ≤ (X \ Y).card := by
    have sm : ({a,b,c} : Finset (MmsAvg.V α)) ⊆ X \ Y := by
      simp only [insert_subset_iff,singleton_subset_iff,mem_sdiff]
      exact ⟨⟨s.f.mx,s.uncommon s.f⟩,⟨s.g.mx,s.uncommon s.g⟩,s.h.mx,s.uncommon s.h⟩
    simpa [s.ab,s.ac,s.bc] using card_le_card sm
  unfold Limit
  omega
end Fan
end
end MmsSolo

namespace MmsSolo
open Finset Classical MmsAvg MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {x y z u v w a b c p q r i j k l : MmsAvg.V α} {X Y : Finset (MmsAvg.V α)}

lemma cross4 (u : X.card ≥ 4) (a : MmsAvg.V α) (m : a ∈ X) :
    ∃ b ∈ X, ∃ c ∈ X, ∃ i ∈ X, a≠b ∧ a≠c ∧ a≠i ∧ b≠c ∧ b≠i ∧ c≠i := by
  have v : 3 ≤ (X.erase a).card := by rw [card_erase_of_mem m]; omega
  obtain ⟨b,h⟩ := card_pos.mp (show 0 < (X.erase a).card by omega)
  have w : 2 ≤ ((X.erase a).erase b).card := by rw [card_erase_of_mem h]; omega
  obtain ⟨c,g,i,l,s⟩ := twoPick w w
  obtain ⟨bc,k⟩ := mem_erase.mp g
  obtain ⟨bi,q⟩ := mem_erase.mp l
  obtain ⟨ba,bx⟩ := mem_erase.mp h
  obtain ⟨ca,cx⟩ := mem_erase.mp k
  obtain ⟨ia,ix⟩ := mem_erase.mp q
  exact ⟨b,bx,c,cx,i,ix,ba.symm,ca.symm,ia.symm,bc.symm,bi.symm,s⟩

lemma rectAux (e : Edge X Y z a p) (f : Edge X Y z b q)
    (s : Edge X Y z b r) (g : Edge X Y z b i)
    (ab : a ≠ b) (pq : p ≠ q) (pr : p ≠ r) (pi : p ≠ i)
    (qr : q ≠ r) (qi : q ≠ i) (ri : r ≠ i)
    (h : Edge X Y z a q) (j : Edge X Y z a r)
    (m : N a p q) (n : N a p r) : False := by
  have w := (g.cross h ab.symm qi.symm).resolve_right (fun b =>
    clash _ b.region n.region (by
      rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
      exact ⟨⟨(e.dy f pq).symm,f.dy s qr⟩,(e.dy g pi).symm,(s.dy g ri).symm⟩))
  have k := (g.cross j ab.symm ri.symm).resolve_right (fun b =>
    clash _ b.region m.region (by
      rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
      exact ⟨⟨(e.dy s pr).symm,(f.dy s qr).symm⟩,(e.dy g pi).symm,(f.dy g qi).symm⟩))
  rcases e.rev.cross g.rev pi ab with l|l
  · exact N.unique e.ne m l n (e.dx g ab) (e.dy f pq) (e.dy s pr) (f.dy s qr)
  exact N.unique g.ne w l k (e.dx g ab).symm (f.dy g qi).symm (s.dy g ri).symm (f.dy s qr)

lemma rectangle (ny : 4 ≤ Y.card) (ab : a ≠ b)
    (l : ∀ v ∈ Y, Edge X Y z a v) (t : ∀ v ∈ Y, Edge X Y z b v) : False := by
  obtain ⟨p,u⟩ := card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨q,v,r,w,i,o,pq,pr,pi,qr,qi,ri⟩ := cross4 ny p u
  have du (x : MmsAvg.V α) (m : x ∈ Y) (n : p ≠ x)
      (j : MmsAvg.V α) (d : j ∈ Y) (k : MmsAvg.V α) (e : k ∈ Y)
      (pj : p ≠ j) (pk : p ≠ k) (xj : x ≠ j) (xk : x ≠ k) (jk : j ≠ k) :
      N a p x ∨ N b p x := by
    by_contra! no
    have g := ((l p u).cross (t x m) ab n).resolve_left no.1
    have h := ((t p u).cross (l x m) ab.symm n).resolve_left no.2
    rcases (l j d).cross (t k e) ab jk with y|y
    · apply clash _ h.region y.region
      rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
      exact ⟨⟨(l x m).dy (l j d) xj,(l x m).dy (l k e) xk⟩,
        (l p u).dy (l j d) pj,(l p u).dy (l k e) pk⟩
    apply clash _ g.region y.region
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨(l x m).dy (l k e) xk,(l x m).dy (l j d) xj⟩,
      (l p u).dy (l k e) pk,(l p u).dy (l j d) pj⟩
  have one := du q v pq r w i o pr pi qr qi ri
  have two := du r w pr q v i o pq pi qr.symm ri qi
  have three := du i o pi q v r w pq pr qi.symm ri.symm qr
  have reject (a b : MmsAvg.V α) (n : a ≠ b) (f : ∀ y ∈ Y, Edge X Y z a y)
      (g : ∀ y ∈ Y, Edge X Y z b y) :
      ¬N a p q ∨ ¬N a p r := by
    by_contra! h
    exact rectAux (f p u) (g q v) (g r w) (g i o) n pq pr pi qr qi ri (f q v) (f r w) h.1 h.2
  have h1 := reject a b ab l t
  have h2 := reject b a ab.symm t l
  have h3 := rectAux (l p u) (t q v) (t i o) (t r w) ab pq pi pr qi qr ri.symm (l q v) (l i o)
  have h4 := rectAux (t p u) (l q v) (l i o) (l r w) ab.symm pq pi pr qi qr ri.symm (t q v) (t i o)
  have h5 := rectAux (l p u) (t r w) (t i o) (t q v) ab pr pi pq ri qr.symm qi.symm (l r w) (l i o)
  have h6 := rectAux (t p u) (l r w) (l i o) (l q v) ab.symm pr pi pq ri qr.symm qi.symm (t r w) (t i o)
  rcases one with u|u <;> rcases two with v|v <;> rcases three with w|w <;>
    first | exact h3 u w | exact h4 u w | exact h5 v w | exact h6 v w | tauto
end
end MmsSolo

namespace MmsSolo
open Finset Classical MmsAvg MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {x y z u v w a b c p q r i j k l : MmsAvg.V α} {X Y : Finset (MmsAvg.V α)}

lemma dropTwo {β : Type} {S T : Finset β} (sub : S ⊆ T) {x y : β}
    (m : x ∈ T) (n : y ∈ T) (p : x ∉ S) (q : y ∉ S) (d : x ≠ y) :
    S.card + 2 ≤ T.card := by
  classical
  have f : insert x (insert y S) ⊆ T := insert_subset m (insert_subset n sub)
  have u := card_le_card f
  simp [d,p,q] at u
  omega

lemma move (e : Edge X Y z a u) (f : Edge X Y z b v)
    (ab : a ≠ b) (uv : u ≠ v) (m : u ∈ X) (n : v ∈ X) (bu : b ≠ u) (av : a ≠ v) : False :=
  noFour e.ne f.ne e.fail f.fail (e.dx f ab) (e.dy f uv) (e.sx e.mx n av) (e.sx m f.mx bu.symm)

lemma twoRows (nx : 4 ≤ X.card) (eq : X.card = Y.card) (ab : a ≠ b)
    (sub : ∀ i j, Edge X Y z i j → i=a ∨ i=b) : Limit X Y z := by
  let T := ({a,b} : Finset (MmsAvg.V α)) ×ˢ Y
  have size : T.card = X.card + Y.card := by rw [card_product,card_pair ab,eq,two_mul]
  have le : pairs X Y z ⊆ T := by
    rintro ⟨i,j⟩ m
    have g := ep.mp m
    exact mem_product.mpr ⟨by simpa using sub i j g,g.my⟩
  constructor
  · by_contra! no
    have e := eq_of_subset_of_card_le le (show T.card ≤ (pairs X Y z).card by omega)
    exact rectangle (z:=z) (X:=X) (Y:=Y) (by omega) ab
      (fun v m => ep.mp (e.symm ▸ (show (a,v) ∈ T by simp [T,m])))
      (fun v m => ep.mp (e.symm ▸ (show (b,v) ∈ T by simp [T,m])))
  intro d
  rw [←size]
  by_cases m : a ∈ Y ∧ b ∈ Y
  · exact dropTwo le (x:=(a,a)) (y:=(b,b)) (by simp [T,m.1]) (by simp [T,m.2])
      (fun h => (ep.mp h).ne rfl) (fun h => (ep.mp h).ne rfl) (by simp [ab])
  have c : 1 < ((X ∩ Y) \ {a,b}).card := by
    have l : ((X ∩ Y) ∩ {a,b}).card ≤ 1 := by
      apply card_le_one.mpr
      intro i h j l
      simp only [mem_inter,mem_insert,mem_singleton] at h l
      grind
    have v := card_sdiff_add_card_inter (X ∩ Y) {a,b}
    omega
  obtain ⟨u,h,v,l,uv⟩ := twoPick c c
  simp only [mem_sdiff,mem_inter,mem_insert,mem_singleton,not_or] at h l
  have bad1 : (a,u) ∉ pairs X Y z ∨ (b,v) ∉ pairs X Y z := by
    by_contra! k
    exact move (ep.mp k.1) (ep.mp k.2) ab uv h.1.1 l.1.1 (Ne.symm h.2.2) (Ne.symm l.2.1)
  have bad2 : (a,v) ∉ pairs X Y z ∨ (b,u) ∉ pairs X Y z := by
    by_contra! k
    exact move (ep.mp k.1) (ep.mp k.2) ab uv.symm l.1.1 h.1.1 (Ne.symm l.2.2) (Ne.symm h.2.1)
  rcases bad1 with m|m <;> rcases bad2 with n|n <;>
    exact dropTwo le (by simp [T,h.1.2,l.1.2]) (by simp [T,h.1.2,l.1.2]) m n
      (by simp [ab,ab.symm,uv,uv.symm])

lemma mixed (nx : 4 ≤ X.card) (mx : a ∈ X) (my : b ∈ Y)
    (sub : ∀ i j, Edge X Y z i j → i=a ∨ j=b) : Limit X Y z := by
  let T := ({a} ×ˢ Y) ∪ (X ×ˢ {b})
  have size : T.card + 1 = X.card + Y.card := by
    have h : ({a} ×ˢ Y) ∩ (X ×ˢ {b}) = ({(a,b)} : Finset _) := by
      ext ⟨u,v⟩
      simp only [mem_inter,mem_product,mem_singleton,Prod.mk.injEq]
      grind
    have d := card_union_add_card_inter ({a} ×ˢ Y) (X ×ˢ {b})
    rw [h,card_singleton,card_product,card_product,card_singleton,card_singleton,
      one_mul,mul_one,add_comm Y.card] at d
    exact d
  have le : pairs X Y z ⊆ T := by
    rintro ⟨i,j⟩ m
    have g := ep.mp m
    rcases sub i j g with rfl|rfl
    · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _,g.my⟩)
    exact mem_union_right _ (mem_product.mpr ⟨g.mx,mem_singleton_self _⟩)
  have l := card_le_card le
  refine ⟨by omega,?_⟩
  intro k
  by_contra! bad
  have same := eq_of_subset_of_card_le le (show T.card ≤ (pairs X Y z).card by omega)
  have e (i) (m : i ∈ X) : Edge X Y z i b := ep.mp (by rw [same]; simp [T,m])
  have f (j) (m : j ∈ Y) : Edge X Y z a j := ep.mp (by rw [same]; simp [T,m])
  have x : a ∉ Y := fun w => (f a w).ne rfl
  have y : b ∉ X := fun w => (e b w).ne rfl
  obtain ⟨u,h,v,m,uv⟩ := twoPick (show 1 < (X ∩ Y).card by omega) (show 1 < (X ∩ Y).card by omega)
  obtain ⟨u1,u2⟩ := mem_inter.mp h
  obtain ⟨v1,v2⟩ := mem_inter.mp m
  have g := f u u2
  have t := e v v1
  obtain ⟨A,B,wa,wb,sa,sb,d⟩ := both (e a mx).ne
  apply clash _ (g.fail.need wa (full _) ((g.sx mx u1 g.ne).mono_left sa))
    (t.fail.need (full _) wb ((g.sy v2 my t.ne).mono_right sb))
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨(g.dx t (fun w => x (w ▸ v2))).mono_left sa,d⟩,g.sx u1 v1 uv,
    (g.dy t (fun w => y (w ▸ u1))).mono_right sb⟩
end
end MmsSolo

namespace MmsSolo
open Finset Classical MmsAvg MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {x y z u v w a b c p q r i j k l : MmsAvg.V α} {X Y : Finset (MmsAvg.V α)}
def Large (X Y : Finset (MmsAvg.V α)) (z : MmsAvg.V α) :=
  ∃ a p q r, Edge X Y z a p ∧ Edge X Y z a q ∧ Edge X Y z a r ∧ p≠q ∧ p≠r ∧ q≠r
def TripleMatch (X Y : Finset (MmsAvg.V α)) (z : MmsAvg.V α) :=
  ∃ a p b q c r, Trio X Y z a p b q c r

lemma largeCase (nx : 4 ≤ X.card) (eq : X.card=Y.card) (m : Large X Y z)
    (no : ¬TripleMatch X Y z) : Limit X Y z := by
  obtain ⟨a,p,q,r,t,u,v,pq,pr,qr⟩ := m
  have linked {b j c k} (f : Edge X Y z b j) (g : Edge X Y z c k) (ab : a ≠ b) (ac : a ≠ c) :
      b=c ∨ j=k := by
    by_contra! bad
    have hit (i) (e : Edge X Y z a i) : i=j ∨ i=k := by
      by_contra! h
      exact no ⟨a,i,b,j,c,k,e,f,g,ab,ac,bad.1,h.1,h.2,bad.2⟩
    have l := hit p t
    have w := hit q u
    have s := hit r v
    grind
  by_cases find : ∃ b j, Edge X Y z b j ∧ a≠b
  · obtain ⟨b,j,f,ab⟩ := find
    by_cases h : ∃ c k, Edge X Y z c k ∧ a≠c ∧ b≠c
    · obtain ⟨c,k,g,ac,bc⟩ := h
      have jk := (linked f g ab ac).resolve_left bc
      refine mixed nx t.mx f.my ?_
      intro i y e
      by_cases l : a=i
      · exact Or.inl l.symm
      have w := linked e f l ab
      have s := linked e g l ac
      grind
    exact twoRows nx eq ab fun i y e => by
      by_contra! w
      exact h ⟨i,y,e,w.1.symm,w.2.symm⟩
  exact mixed nx t.mx t.my fun i y e => Or.inl (byContradiction fun w => find ⟨i,y,e,(Ne.symm w)⟩)

def star (X Y : Finset (MmsAvg.V α)) (z a p : MmsAvg.V α) :=
  (pairs X Y z).filter fun t => t.1=a ∨ t.2=p

lemma star_le (e : Edge X Y z a p) (f : ¬Large X Y z) (g : ¬Large Y X z) :
    (star X Y z a p).card ≤ 3 := by
  let A := (pairs X Y z).filter fun t => t.1=a ∧ t.2≠p
  let B := (pairs X Y z).filter fun t => t.2=p ∧ t.1≠a
  have one : A.card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨x,y⟩ m ⟨u,v⟩ n
    obtain ⟨m1,m2,m3⟩ := mem_filter.mp m
    obtain ⟨n1,n2,n3⟩ := mem_filter.mp n
    change x=a at m2
    change u=a at n2
    subst x u
    exact Prod.ext rfl (byContradiction fun h => f
      ⟨a,p,y,v,e,ep.mp m1,ep.mp n1,m3.symm,n3.symm,h⟩)
  have two : B.card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨x,y⟩ m ⟨u,v⟩ n
    obtain ⟨m1,m2,m3⟩ := mem_filter.mp m
    obtain ⟨n1,n2,n3⟩ := mem_filter.mp n
    change y=p at m2
    change v=p at n2
    subst y v
    exact Prod.ext (byContradiction fun h => g
      ⟨p,a,x,u,e.rev,(ep.mp m1).rev,(ep.mp n1).rev,m3.symm,n3.symm,h⟩) rfl
  have sub : star X Y z a p ⊆ insert (a,p) (A ∪ B) := by
    rintro ⟨i,j⟩ m
    simp only [star,mem_filter] at m
    simp only [A,B,mem_insert,mem_union,mem_filter,Prod.mk.injEq]
    tauto
  have l := (card_le_card sub).trans (card_insert_le _ _)
  have w := card_union_le A B
  omega

lemma smallCase (f : ¬Large X Y z) (g : ¬Large Y X z)
    (no : ¬TripleMatch X Y z) : (pairs X Y z).card ≤ 6 := by
  by_contra! h
  obtain ⟨⟨a,p⟩,m⟩ := card_pos.mp (show 0 < (pairs X Y z).card by omega)
  have e := ep.mp m
  have u := star_le e f g
  obtain ⟨⟨b,q⟩,n,j⟩ := exists_mem_notMem_of_card_lt_card (show
    (star X Y z a p).card < (pairs X Y z).card by omega)
  have t := ep.mp n
  have v := star_le t f g
  have w := card_union_le (star X Y z a p) (star X Y z b q)
  obtain ⟨⟨c,r⟩,l,k⟩ := exists_mem_notMem_of_card_lt_card (show
    (star X Y z a p ∪ star X Y z b q).card < (pairs X Y z).card by omega)
  have d := ep.mp l
  simp only [star,mem_union,mem_filter,l,n,true_and,not_or] at j k
  exact no ⟨a,p,b,q,c,r,e,t,d,(Ne.symm j.1),(Ne.symm k.1.1),(Ne.symm k.2.1),(Ne.symm j.2),(Ne.symm k.1.2),(Ne.symm k.2.2)⟩

lemma bound (nx : 4 ≤ X.card) (eq : X.card=Y.card) (z : MmsAvg.V α) : Limit X Y z := by
  have ny : 4 ≤ Y.card := eq ▸ nx
  by_cases m : HasFan X Y z
  · obtain ⟨_,_,_,_,_,_,s⟩ := m
    exact s.limit nx eq
  by_cases h : TripleMatch X Y z
  · obtain ⟨_,_,_,_,_,_,s⟩ := h
    exact s.small m nx ny
  by_cases l : Large X Y z
  · exact largeCase nx eq l h
  by_cases k : Large Y X z
  · apply Limit.rev eq
    apply largeCase ny eq.symm k
    rintro ⟨_,_,_,_,_,_,s⟩
    exact h ⟨_,_,_,_,_,_,s.rev⟩
  have a := smallCase l k h
  unfold Limit
  omega
end
end MmsSolo

namespace MmsSolo
open Finset Classical MmsAvg MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α]
variable {x y z u v w a b c p q r i j k l : MmsAvg.V α} {X Y : Finset (MmsAvg.V α)}

lemma translate {n : ℕ} {a b : Fin n → MmsAvg.V α}
    (hn : 4 ≤ n) (s : Pairwise fun i j => Apart (a i) (a j))
    (t : Pairwise fun i j => Apart (b i) (b j))
    (z : MmsAvg.V α)
    (F B : Finset (Fin n × Fin n))
    (u : ∀ p, p ∈ F ↔ a p.1 ≠ b p.2)
    (v : ∀ p, p ∈ B ↔ p ∈ F ∧ Fail (a p.1) (b p.2) z) :
    n * B.card ≤ 2 * F.card := by
  have hb : B.card = (pairs (row a) (row b) z).card := by
    apply card_bij fun p _ => (a p.1,b p.2)
    · intro p m
      have e := (v p).mp m
      exact ep.mpr ⟨lab_sep s,lab_sep t,atRow _ _,atRow _ _,(u _).mp e.1,e.2⟩
    · intro i _ j _ h
      exact Prod.ext (lab_inj s (Prod.mk.inj h).1) (lab_inj t (Prod.mk.inj h).2)
    rintro ⟨x,y⟩ m
    have e := ep.mp m
    obtain ⟨i,_,rfl⟩ := mem_image.mp e.mx
    obtain ⟨j,_,rfl⟩ := mem_image.mp e.my
    exact ⟨(i,j),(v _).mpr ⟨(u _).mpr e.ne,e.fail⟩,rfl⟩
  have c := goodPairs (lab_inj s) (lab_inj t) F u
  have d := bound (X:=row a) (Y:=row b) (by rw [lab_card s]; exact hn)
    ((lab_card s).trans (lab_card t).symm) z
  unfold Limit at d
  rw [←hb,lab_card s,lab_card t] at d
  have p : (row a ∩ row b).card ≤ n := (card_le_card inter_subset_left).trans_eq (lab_card s)
  by_cases h : 2 * (row a ∩ row b).card > n
  · have r := Nat.mul_le_mul_left n (d.2 h)
    rw [mul_add,mul_add] at r
    omega
  have r := Nat.mul_le_mul_left n d.1
  rw [mul_add,mul_one,mul_add] at r
  omega
end
end MmsSolo

theorem mms_single_rule_extension {α : Type} [DecidableEq α] (n : ℕ) (hn : 4 ≤ n)
    (C D : Fin n → Finset α) (Z : Finset α)
    (U V : Fin n → Finset α → Prop) (W : Finset α → Prop)
    (F B : Finset (Fin n × Fin n)) :
    (Pairwise fun j k => Disjoint (C j) (C k)) →
    (Pairwise fun j k => Disjoint (D j) (D k)) →
    (∀ j, mms_self_dual (C j) (U j)) → (∀ j, mms_self_dual (D j) (V j)) →
    mms_self_dual Z W →
    (∀ p, p ∈ F ↔ ∃ S T, U p.1 S ∧ V p.2 T ∧ Disjoint S T) →
    (∀ p, p ∈ B ↔ p ∈ F ∧ ¬∃ S T L, U p.1 S ∧ V p.2 T ∧ W L ∧
      Disjoint S T ∧ Disjoint S L ∧ Disjoint T L) →
    n * B.card ≤ 2 * F.card := by
  classical
  intro s t f g h u v
  choose a ha using fun i => MmsAvg.core (U i) (C i) (f i)
  choose b hb using fun i => MmsAvg.core (V i) (D i) (g i)
  obtain ⟨z,hz⟩ := MmsAvg.core W Z h
  have ca (i) : (a i).val.C ⊆ C i := (a i).property _ (by rw [ha]; exact f i)
  have cb (i) : (b i).val.C ⊆ D i := (b i).property _ (by rw [hb]; exact g i)
  apply MmsSolo.translate (a:=a) (b:=b) hn
    (fun i j n => (s n).mono (ca i) (ca j)) (fun i j n => (t n).mono (cb i) (cb j)) z F B
  · intro p
    rw [u p,←ha p.1,←hb p.2,MmsTrio.two_iff]
    exact ⟨fun l e => l (by rw [e]),fun l e => l (MmsAvg.same e)⟩
  intro p
  rw [v p]
  simp only [MmsAvg.Fail,MmsTrio.Pack,ha,hb,hz]
