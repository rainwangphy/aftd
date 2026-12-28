import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsProtectedTwoTwoOne
import AFTD.Kb.GameTheoryEconomics.MmsTightThreeTwoOneOne
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsThreeTriplesExchange
import AFTD.Kb.GameTheoryEconomics.MmsThreeTriplesRainbow
import AFTD.Kb.GameTheoryEconomics.MmsPairOrientationNecessary
import AFTD.Kb.GameTheoryEconomics.MmsTightFourThreeOneOne
import AFTD.Kb.GameTheoryEconomics.MmsFourFourTwoRainbow
import AFTD.Kb.GameTheoryEconomics.MmsTightFiveFourOne
import AFTD.Kb.GameTheoryEconomics.MmsOneSpareFiveFour
import AFTD.Kb.GameTheoryEconomics.MmsDisjointPairsFiveFour
import AFTD.Kb.GameTheoryEconomics.MmsThreeThreeTwoStrictExchange
import AFTD.Kb.GameTheoryEconomics.MmsMinimumFiveFourOne
import AFTD.Kb.GameTheoryEconomics.MmsSpareStrictOrFiveFive
import AFTD.Kb.GameTheoryEconomics.MmsDisjointPairsFourFourOne
import AFTD.Kb.GameTheoryEconomics.MmsFourTwoTwoStrictExchange
import AFTD.Kb.GameTheoryEconomics.MmsFiveOrThreeDoubles
import AFTD.Kb.GameTheoryEconomics.MmsDenseMinimumFiveFour
import AFTD.Kb.GameTheoryEconomics.MmsRestrictedSpareSquare
import AFTD.Kb.GameTheoryEconomics.MmsForcedGridAndNine
import AFTD.Kb.GameTheoryEconomics.MmsSquareWithSpareToNine
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsFiveDoublePivot
import AFTD.Kb.GameTheoryEconomics.MmsThreeQuotaRigidity
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsThreeTypesOneFewer
import AFTD.Kb.GameTheoryEconomics.MmsFullGridAllPairs
import AFTD.Kb.GameTheoryEconomics.MmsFourFourOneToFourTwoOneOne
import AFTD.Kb.GameTheoryEconomics.MmsFiveOrEightOnThree
import AFTD.Kb.GameTheoryEconomics.MmsFiveFourOneRainbow
import AFTD.Kb.GameTheoryEconomics.MmsThreeThreeOneOneRainbow

/-!
# mms_five_or_three_three_two

Topic: fair_division   Node: 607785c9abdb

Provenance: helper lemma. OP-4106, IN-3060. Toward subadditive_half_mms_five. Compare arXiv:2502.05141, arXiv:2612.31277 §4, the 34-good result 2026-12-27-op-4106-2, subadditive_half_mms_five_41 and subadditive_half_mms_five_eight_on_three. See state/campaigns/subadditive_half_mms_five/mixed.md.

On a finite set, each of five rows has five pairwise disjoint classes with monotone self-dual winning rules. Every accepted subset of a class is a win of its row. Then either all five rows have simultaneous disjoint wins, or some three different rows have eight simultaneous disjoint wins with multiplicities three, three and two.
-/

set_option maxHeartbeats 1600000
namespace MmsSpares
open MmsCube
open Finset MmsNext MmsGuard MmsDouble
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {R : I → I → Finset α → Prop}
    {a b c d e i j k : I} {T U V G S : Finset α}
variable {X Y : Finset α} [Fintype α]
open MmsNarrow

theorem fatEdge (h : Counter W C R) (low : Low W) (n : Roles a b c d e)
    (q : P W U [a,b,c]) (tu : Disjoint T U) (sub : T ∪ U ⊆ G)
    (w : W c S) (gs : Disjoint G S) (edge : Edge C R d e T U) (i j : I) :
    ∃ l, l ≠ i ∧ Square W d e (G ∪ ((S ∩ C d l) \ C e j)) := by
  have good : ∃ l, l ≠ i ∧ ∀ r, Arrow C R e d U (T ∪ S) r l := by
    by_contra no
    have bad (l : I) : ∃ r, l ≠ i → ¬ Arrow C R e d U (T ∪ S) r l := by
      by_cases li : l = i
      · exact ⟨0,fun ne => (ne li).elim⟩
      obtain ⟨r,miss⟩ := not_forall.mp
        (show ¬ ∀ r, Arrow C R e d U (T ∪ S) r l from fun z => no ⟨l,li,z⟩)
      exact ⟨r,fun _ => miss⟩
    choose f hf using bad
    apply guardedFive h low n tu (gs.mono_left (subset_union_left.trans sub))
      (gs.mono_left (subset_union_right.trans sub)) w i f (fun _ => i)
    · exact fun l li => initial h (turnRoles n) q _ _ (hf l li)
    · exact fun r => (h.rule e r).1 _ _ subset_union_left (edge.2 r i)
    exact fun _ li => li.symm
  obtain ⟨l,li,col⟩ := good
  refine ⟨l,li,?_⟩
  have dp := allBut (S := T ∪ (U ∩ C e j)) h l (fun k _ => edge.1 k j)
  have ep := allBut (S := U ∪ ((T ∪ S) ∩ C d l)) h j (fun r _ => col r)
  have off : Disjoint ((T ∪ (U ∩ C e j)) \ C d l)
      ((U ∪ ((T ∪ S) ∩ C d l)) \ C e j) := by
    apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨uz,nd⟩ := mem_sdiff.mp hz
    obtain ⟨vz,ne⟩ := mem_sdiff.mp hy
    exact disjoint_left.mp tu
      ((mem_union.mp uz).resolve_right (fun g => ne (mem_inter.mp g).2))
      ((mem_union.mp vz).resolve_right (fun g => nd (mem_inter.mp g).2))
  apply (dp.join ep off).up
  refine union_subset (sdiff_subset.trans ((union_subset (subset_union_left.trans sub)
    (inter_subset_left.trans (subset_union_right.trans sub))).trans subset_union_left)) ?_
  intro z hz
  obtain ⟨uz,ne⟩ := mem_sdiff.mp hz
  rcases mem_union.mp uz with u|v
  · exact mem_union_left _ (sub (mem_union_right _ u))
  obtain ⟨ts,dl⟩ := mem_inter.mp v
  rcases mem_union.mp ts with t|s
  · exact mem_union_left _ (sub (mem_union_left _ t))
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨s,dl⟩,ne⟩)

theorem fatSquare (h : Counter W C R) (low : Low W) (n : Roles a b c d e)
    (p : P W G [a,a,b,b,c,c]) (w : W c S) (v : W c V)
    (gs : Disjoint G S) (gv : Disjoint G V) (sv : Disjoint S V) (i j : I) :
    ∃ l, l ≠ i ∧ Square W d e (G ∪ ((S ∩ C d l) \ C e j)) := by
  have perm : ([0,0,1,1,2,2] : List I).Perm [0,1,2,0,1,2] := by decide
  have z : P W G ([a,b,c] ++ [a,b,c]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,U,sub,tu,t,u⟩ := z.pieces
  have rot : ([0,1,2] : List I).Perm [2,0,1] := by decide
  have n' : Roles c a b d e := by
    obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
    exact ⟨ac.symm,bc.symm,cd,ce,ab,ad,ae,bd,be,de⟩
  have x : P W (S ∪ V) [c,c] := (one w).join (one v) sv
  have xg : Disjoint (S ∪ V) G := (disjoint_union_right.mpr ⟨gs,gv⟩).symm
  rcases orient422 low h n' (t.shuffle (rot.map ![a,b,c,d,e]))
    (u.shuffle (rot.map ![a,b,c,d,e])) x tu (xg.mono_right (subset_union_left.trans sub))
    (xg.mono_right (subset_union_right.trans sub)) with edge|edge
  · exact fatEdge h low n u tu sub w gs edge i j
  exact fatEdge h low n t tu.symm ((union_comm U T).subset.trans sub) w gs edge i j

def Free332 (W : I → Finset α → Prop) :=
  ¬ ∃ a b c : I, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P W univ [a,a,a,b,b,b,c,c]

def Block (C : I → I → Finset α) (R : I → I → Finset α → Prop) (d e : I)
    (T : Finset α) :=
  ∀ (i j : I) (D E : Finset α), D ⊆ C d i → E ⊆ C e j → R d i D → R e j E →
    Disjoint D E → Disjoint T D → Disjoint T E → False

theorem noTen332 (h : Counter W C R) (no : Free332 W)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (t : Ten W a b) : False := by
  have perm : ([0,0,0,0,0,1,1,1,1,1] : List I).Perm [0,0,0,1,1,0,0,1,1,1] := by decide
  have raw : P W univ ([a,a,a,b,b] ++ [a,a,b,b,b]) := P.shuffle t (perm.map ![a,b,c,a,b])
  obtain ⟨T,U,_,tu,x,y⟩ := raw.pieces
  have bad : ¬ P W (univ \ T) (List.replicate 3 c) :=
    fun p => no ⟨c,a,b,ac.symm,bc.symm,ab,((p.join x sdiff_disjoint).up (subset_univ _))⟩
  obtain ⟨_,_,_,q⟩ := hits (m := 3) h c T rfl bad
  have rev : ([0,0,1,1,1] : List I).Perm [1,1,1,0,0] := by decide
  have yy : P W U [b,b,b,a,a] := y.shuffle (rev.map ![a,b,c,a,b])
  exact no ⟨c,b,a,bc.symm,ac.symm,ab.symm,
    ((q.join yy (tu.mono_left inter_subset_right)).up (subset_univ _))⟩

theorem oneOrTwo (h : Counter W C R) (low : Low W) (n : Roles a b c d e)
    (x : P W X [a,a,b,b]) :
    (∃ u v, u ≠ v ∧ R c u X ∧ R c v X) ∨ (∃ t, ∀ i, R c i X ↔ i = t) := by
  have ex : ∃ t, R c t X := by
    by_contra! none
    have cp := fifth (S := univ \ X) (e := c) h fun j =>
      (h.rule c j).1 _ _ (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
        (not_not.mp (mt ((h.rule c j).2 X).mpr (none j)))
    have perm : ([0,0,0,0,0,1,1,2,2] : List I).Perm [0,1,2,0,1,2,0,0,0] := by decide
    have raw : P W ((univ \ X) ∪ X) ([c,a,b] ++ ([c,a,b] ++ [c,c,c])) :=
      (cp.join x sdiff_disjoint).shuffle (perm.map ![c,a,b,d,e])
    obtain ⟨T,M,_,tm,p,m⟩ := raw.pieces
    obtain ⟨U,V,uv,off,q,v⟩ := m.pieces
    obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
    have rot : Roles c a b d e := ⟨ac.symm,bc.symm,cd,ce,ab,ad,ae,bd,be,de⟩
    exact threeSpare low h h rot p q (tm.mono_right (subset_union_left.trans uv)) v
      (tm.symm.mono_left (subset_union_right.trans uv)) off.symm
  obtain ⟨t,hit⟩ := ex
  by_cases m : ∃ u v, u ≠ v ∧ R c u X ∧ R c v X
  · exact .inl m
  exact .inr ⟨t,fun i => ⟨fun w => Classical.byContradiction fun ne => m ⟨i,t,ne,w,hit⟩,
    fun eq => eq.symm ▸ hit⟩⟩

theorem outsideWin (h : Counter W C R) (no : ¬ R c i X) : W c (C c i \ X) :=
  h.ok _ _ _ sdiff_subset (not_not.mp (mt ((h.rule c i).2 X).mpr no))

theorem swapABDE (n : Roles a b c d e) : Roles d e c a b := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  exact ⟨de,cd.symm,ad.symm,bd.symm,ce.symm,ae.symm,be.symm,ac.symm,bc.symm,ab⟩

theorem testSingle (h : Counter W C R) (low : Low W) (n : Roles a b c d e)
    (miss : ¬ R c k G) (sub : X ⊆ G) (x : P W X [a,a,b,b])
    (single : ∃ t, ∀ i, R c i X ↔ i = t) : Many R c k X (C c k \ G) (C d) := by
  obtain ⟨t,hit⟩ := single
  have kt : k ≠ t := fun eq => miss ((h.rule c k).1 _ _ sub ((hit k).mpr eq))
  have fill : ∀ i j : I, ∃ l, i ≠ l ∧ j ≠ l := by decide
  have fill' : ∀ i j k : I, ∃ l, i ≠ l ∧ j ≠ l ∧ k ≠ l := by decide
  obtain ⟨u,ku,tu⟩ := fill k t
  obtain ⟨v,kv,tv,uv⟩ := fill' k t u
  obtain ⟨r,_,kr,tr,ur,vr⟩ := missing kt ku kv tu tv uv
  let F := fun i => C c i \ X
  have w (i) (it : t ≠ i) : W c (F i) :=
    outsideWin h (fun p => it ((hit i).mp p).symm)
  have sep (i j) (ne : i ≠ j) : Disjoint (F i) (F j) :=
    Disjoint.mono sdiff_subset sdiff_subset (h.hd c ne)
  let H := X ∪ (F u ∪ F v)
  let Z := C c k \ G
  have p : P W H [a,a,b,b,c,c] := x.join ((one (w u tu)).join (one (w v tv)) (sep u v uv))
    (disjoint_union_right.mpr ⟨disjoint_sdiff,disjoint_sdiff⟩)
  have off : Disjoint (C c k) (F u ∪ F v) := disjoint_union_right.mpr
    ⟨(h.hd c ku).mono_right sdiff_subset,(h.hd c kv).mono_right sdiff_subset⟩
  have hz : Disjoint H Z := disjoint_union_left.mpr
    ⟨disjoint_sdiff.mono_left sub,off.symm.mono_right sdiff_subset⟩
  have hr : Disjoint H (F r) := disjoint_union_left.mpr
    ⟨disjoint_sdiff,disjoint_union_left.mpr ⟨sep u r ur,sep v r vr⟩⟩
  have zr : Disjoint Z (F r) := Disjoint.mono sdiff_subset sdiff_subset (h.hd c kr)
  intro i
  obtain ⟨l,li,sq⟩ := fatSquare h low n p (outsideWin h miss) (w r tr) hz hr zr i 0
  refine ⟨l,li,?_⟩
  let B := X ∪ (Z ∩ C d l)
  by_contra no
  have hb : Disjoint (H ∪ ((Z ∩ C d l) \ C e 0)) (C c k \ B) :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨disjoint_sdiff.mono_left subset_union_left,off.symm.mono_right sdiff_subset⟩,
      disjoint_sdiff.mono_left (sdiff_subset.trans subset_union_right)⟩
  have rb : Disjoint (F r) (C c k \ B) :=
    Disjoint.mono sdiff_subset sdiff_subset (h.hd c kr.symm)
  have q := (one (w r tr)).join (one (outsideWin h no)) rb
  exact no442 h (swapABDE n) (sq.join q (disjoint_union_right.mpr
    ⟨disjoint_union_left.mpr ⟨hr,zr.mono_left (sdiff_subset.trans inter_subset_left)⟩,hb⟩))

theorem broadTouch (h : Counter W C R) (no : Free332 W) (n : Roles a b c d e)
    (miss : ¬ R c k G) (sub : X ∪ Y ⊆ G) (xy : Disjoint X Y)
    (x : P W X [a,a,b,b]) (y : P W Y [a,a,b,b]) :
    3 ≤ (touch (Ordinary (C c) k) X).card := by
  obtain ⟨ab,ac,_,_,bc,_,_,_,_,_⟩ := n
  have yp : P W Y ([a] ++ [a,b,b]) := y
  obtain ⟨U,H,uh,off,u,w⟩ := yp.pieces
  have hp : P W H ([a,b] ++ [b]) := w
  obtain ⟨V,_,vh,_,v,_⟩ := hp.pieces
  have uy := subset_union_left.trans uh
  have vy := (subset_union_left.trans vh).trans (subset_union_right.trans uh)
  have ux := xy.symm.mono_left uy
  have inc : U ∪ X ⊆ G := union_subset (uy.trans (subset_union_right.trans sub))
    (subset_union_left.trans sub)
  have bad : ¬ P W (univ \ (U ∪ X)) (List.replicate 3 c) := by
    intro z
    exact no ⟨c,a,b,ac.symm,bc.symm,ab,
      ((z.join (u.join x ux) sdiff_disjoint).up (subset_univ _))⟩
  obtain ⟨L,sz,win,_⟩ := hits (m := 3) h c _ rfl bad
  rw [← sz]
  apply card_le_card
  intro l hl
  have ne : l ≠ k := fun eq => miss ((h.rule c k).1 _ _ inc (win k (eq ▸ hl)))
  apply touched.mpr
  simp only [Ordinary,if_neg ne]
  intro silent
  have onlyU : C c l ∩ (U ∪ X) ⊆ U := by
    intro z hz
    obtain ⟨cl,zu⟩ := mem_inter.mp hz
    exact (mem_union.mp zu).resolve_right (disjoint_left.mp silent cl)
  have perm : ([0,0,1,1,0,1] : List I).Perm [0,0,0,1,1,1] := by decide
  have p : P W (X ∪ V) [a,a,a,b,b,b] :=
    (x.join v (xy.mono_right vy)).shuffle (perm.map ![a,b,c,d,e])
  have vu := off.symm.mono_left (subset_union_left.trans vh)
  have two := p.join (one (h.loc (win l hl)))
    ((disjoint_union_left.mpr ⟨ux.symm,vu⟩).mono_right onlyU)
  have bound : X ∪ V ∪ (C c l ∩ (U ∪ X)) ⊆ G :=
    union_subset ((union_subset_union (Subset.refl X) vy).trans sub)
      (inter_subset_right.trans inc)
  have wk : W c (C c k \ G) := h.ok c k _ sdiff_subset
    (not_not.mp (mt ((h.rule c k).2 G).mpr miss))
  exact no ⟨a,b,c,ab,ac,bc,(two.join (one wk)
    (disjoint_sdiff.mono_left bound)).up (subset_univ _)⟩



omit [Fintype α] in
theorem turnBlock (p : Block C R d e T) : Block C R e d T :=
  fun i j D E ds es x y de td te => p j i E D es ds y x de.symm te td

theorem initialBlock (h : Counter W C R) (p : Block C R d e T)
    (i j : I) (no : ¬ Arrow C R d e T U i j) : R e j (T ∪ (C d i \ U)) := by
  have r : R d i (C d i \ (T ∪ (U ∩ C e j))) :=
    Classical.byContradiction fun z => no (((h.rule d i).2 _).mpr z)
  apply ((h.rule e j).2 _).mpr
  intro s
  refine p i j _ _ sdiff_subset sdiff_subset r s ?_
    (disjoint_sdiff.mono_left subset_union_left) (disjoint_sdiff.mono_left subset_union_left)
  apply disjoint_left.mpr
  intro z dx ex
  obtain ⟨zd,nd⟩ := mem_sdiff.mp dx
  obtain ⟨ze,ne⟩ := mem_sdiff.mp ex
  exact ne (mem_union_right _ (mem_sdiff.mpr ⟨zd,fun u =>
    nd (mem_union_right _ (mem_inter.mpr ⟨u,ze⟩))⟩))

theorem reverseAllBlock (h : Counter W C R)
    (p : Block C R d e T) (q : Block C R d e U) (tu : Disjoint T U)
    (no : ¬ Arrow C R d e T U i j) (l : I) (li : l ≠ i) : Arrow C R d e U T l j := by
  by_contra w
  apply MmsOrientation.intersect (h.rule e j) (initialBlock h p i j no) (initialBlock h q l j w)
  intro z _ x y
  rcases mem_union.mp x with x|x <;> rcases mem_union.mp y with y|y
  · exact disjoint_left.mp tu x y
  · exact (mem_sdiff.mp y).2 x
  · exact (mem_sdiff.mp x).2 y
  · exact disjoint_left.mp (h.hd d li.symm) (mem_sdiff.mp x).1 (mem_sdiff.mp y).1

theorem opposedBlock (h : Counter W C R)
    (p : Block C R d e T) (q : Block C R d e U)
    (sub : T ∪ U ⊆ G) (tu : Disjoint T U)
    (x : ¬ Arrow C R d e T U i j) (y : ¬ Arrow C R e d U T j i) :
    Square W d e G :=
  reverseSquare (plainColumn h tu sub
    (reverseAllBlock h (turnBlock q) (turnBlock p) tu.symm y)
    (reverseAllBlock h p q tu x))

theorem chooseSideBlock (h : Counter W C R) (no : Free332 W)
    (n : Roles a b c d e) (p : Block C R d e T) (q : Block C R d e U)
    (sub : T ∪ U ⊆ G) (tu : Disjoint T U) :
    Square W d e G ∨ Full C R d e T U ∨ Full C R e d U T := by
  by_cases sq : Square W d e G
  · exact .inl sq
  right
  by_contra! neg
  obtain ⟨bad,bad'⟩ := neg
  unfold Full at bad bad'
  push Not at bad bad'
  choose g hg using bad
  choose f hf using bad'
  obtain ⟨_,_,ad,ae,_,_,_,_,_,de⟩ := n
  apply noTen332 h no de ad.symm ae.symm
  apply tenFrom h tu.symm f g (fun i => initialBlock h (turnBlock q) _ _ (hf i))
    (fun j => initialBlock h p _ _ (hg j))
  intro i eq
  have z := hg (f i)
  rw [eq] at z
  exact sq (opposedBlock h p q sub tu z (hf i))

theorem guardedColumnBlock (h : Counter W C R) (low : Low W) (n : Roles a b c d e)
    (p : Block C R d e T) (q : Block C R d e U) (tu : Disjoint T U)
    (w : W c S) (gs : Disjoint G S) (sub : T ∪ U ⊆ G)
    (full : Full C R d e T U) : Square W d e (G ∪ S) := by
  obtain ⟨j,col⟩ := full
  have ut : U ∪ T ⊆ G := (union_comm U T).subset.trans sub
  by_contra no
  have bad (l : I) : ∃ r, ¬ Arrow C R e d U (T ∪ S) r l := by
    by_contra! good
    exact no (P.up (reverseSquare (crossColumn h tu.symm ut
      (i := j) (j := l) (fun r _ => good r) (fun m _ => col m)))
      (union_subset_union (Subset.refl _) inter_subset_left))
  choose f hf using bad
  have other (r : I) : ∃ m, ¬ Arrow C R e d T U r 0 → ¬ Arrow C R d e T (U ∪ S) m r := by
    by_cases pos : Arrow C R e d T U r 0
    · exact ⟨0,fun neg => (neg pos).elim⟩
    have rev := reverseAllBlock h (turnBlock p) (turnBlock q) tu pos
    have ex : ∃ m, ¬ Arrow C R d e T (U ∪ S) m r := by
      by_contra! good
      exact no (P.up (crossColumn h tu sub (fun m _ => good m) rev)
        (union_subset_union (Subset.refl _) inter_subset_left))
    obtain ⟨m,mx⟩ := ex
    exact ⟨m,fun _ => mx⟩
  choose g hg using other
  let g' := fun r => if Arrow C R e d T U r 0 then 0 else g r
  apply guardedFive h low n tu (gs.mono_left (subset_union_left.trans sub))
    (gs.mono_left (subset_union_right.trans sub)) w 0 f g'
  · exact fun l _ => initialBlock h (turnBlock q) _ _ (hf l)
  · intro r
    by_cases z : Arrow C R e d T U r 0
    · exact (h.rule _ _).1 _ _ subset_union_left z
    have z' := initialBlock h p _ _ (hg r z)
    have eq : g' r = g r := if_neg z
    rw [eq]
    exact (h.rule _ _).1 _ _ (union_subset_union subset_union_left (Subset.refl _)) z'
  intro l li eq
  by_cases t : Arrow C R e d T U (f l) 0
  · have r : g' (f l) = 0 := if_pos t
    exact li (eq.symm.trans r)
  have gl : g (f l) = l := (show g' (f l) = g (f l) from if_neg t).symm.trans eq
  have a1 : ¬ Arrow C R e d U T (f l) l :=
    fun u => hf l ((h.rule _ _).1 _ _ (union_subset_union (Subset.refl _)
      (inter_subset_inter subset_union_left (Subset.refl _))) u)
  have hm := hg (f l) t
  rw [gl] at hm
  have a2 : ¬ Arrow C R d e T U l (f l) :=
    fun u => hm ((h.rule _ _).1 _ _ (union_subset_union (Subset.refl _)
      (inter_subset_inter subset_union_left (Subset.refl _))) u)
  exact no (P.up (opposedBlock h p q sub tu a2 a1) subset_union_left)

theorem guardedBlock (h : Counter W C R) (no : Free332 W) (low : Low W)
    (n : Roles a b c d e) (p : Block C R d e T) (q : Block C R d e U)
    (tu : Disjoint T U) (w : W c S) (gs : Disjoint G S) (sub : T ∪ U ⊆ G) :
    Square W d e (G ∪ S) := by
  rcases chooseSideBlock h no n p q sub tu with sq|l|r
  · exact P.up sq subset_union_left
  · exact guardedColumnBlock h low n p q tu w gs sub l
  exact reverseSquare (guardedColumnBlock h low (turnRoles n) (turnBlock q) (turnBlock p)
    tu.symm w gs ((union_comm U T).subset.trans sub) r)

theorem thirdGood (h : Counter W C R) (u v : I)
    (many : 3 ≤ (touch (Ordinary (C c) k) Y).card) :
    ∃ z ∈ Y, z ∉ C c k ∧ z ∉ C c u ∧ z ∉ C c v := by
  have small : ({u,v} : Finset I).card ≤ 2 := by
    simpa using (card_insert_le u ({v} : Finset I))
  have notSub : ¬ touch (Ordinary (C c) k) Y ⊆ ({u,v} : Finset I) :=
    fun sub => by have le := many.trans ((card_le_card sub).trans small); omega
  obtain ⟨i,hi,away⟩ := not_subset.mp notSub
  obtain ⟨z,zi,zy⟩ := not_disjoint_iff.mp (touched.mp hi)
  have ik : i ≠ k := by
    intro eq
    simp [Ordinary,eq] at zi
  have mem : z ∈ C c i := by simpa [Ordinary,ik] using zi
  have notin (l : I) (il : i ≠ l) : z ∉ C c l := disjoint_left.mp (h.hd c il) mem
  simp only [mem_insert,mem_singleton,not_or] at away
  exact ⟨z,zy,notin k ik,notin u away.1,notin v away.2⟩

theorem keepGood (h : Counter W C R) (n : Roles a b c d e)
    (mn : ∀ H, Pivot W R c k H → (G \ C c k).card ≤ (H \ C c k).card)
    (miss : ¬ R c k G) (sub : S ⊆ G) (sq : Square W d e S)
    {z : α} (zg : z ∈ G) (zk : z ∉ C c k) : z ∈ S := by
  have nh : ¬ R c k S := fun w => miss ((h.rule c k).1 _ _ sub w)
  have le := mn S ⟨d,e,a,b,swapABDE n,sq,nh⟩
  have eq := eq_of_subset_of_card_le (sdiff_subset_sdiff sub (Subset.refl (C c k))) le
  exact (mem_sdiff.mp (eq.symm.subset (mem_sdiff.mpr ⟨zg,zk⟩))).1

theorem formBlock (h : Counter W C R) (low : Low W) (n : Roles a b c d e)
    (mn : ∀ H, Pivot W R c k H → (G \ C c k).card ≤ (H \ C c k).card)
    (miss : ¬ R c k G) (sub : X ∪ Y ⊆ G) (xy : Disjoint X Y)
    (x : P W X [a,a,b,b]) (t : P W T [a,b]) (ty : T ⊆ Y)
    {u v r s : I} (uv : u ≠ v) (uy : R c u Y) (vy : R c v Y)
    (ur : u ≠ r) (vr : v ≠ r) (us : u ≠ s) (vs : v ≠ s)
    (rs : r ≠ s) (sx : ¬ R c s X)
    {z : α} (zy : z ∈ Y) (zk : z ∉ C c k) (zu : z ∉ C c u) (zv : z ∉ C c v)
    (zt : z ∉ C c r ∩ T) : Block C R d e (T ∪ (C c r ∩ X)) := by
  intro i j D E di ej wd we de td te
  have dt := td.mono_left subset_union_left
  have et := te.mono_left subset_union_left
  let S := C c r ∩ (T ∪ D ∪ E)
  have w : W c S := by
    obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de'⟩ := n
    have perm : Roles a b d e c := ⟨ab,ad,ae,ac,bd,be,bc,de',cd.symm,ce.symm⟩
    exact h.loc (h.cover perm (t.join (one (h.ok _ _ _ di wd)) dt)
      (h.ok _ _ _ ej we) (disjoint_union_left.mpr ⟨et,de⟩)
      subset_union_left (fun _ g _ => mem_union_right _ g))
  have xs : Disjoint X S := by
    apply disjoint_left.mpr
    intro q xq hq
    obtain ⟨r',q'⟩ := mem_inter.mp hq
    have qt : q ∈ T ∪ (C c r ∩ X) := mem_union_right _ (mem_inter.mpr ⟨r',xq⟩)
    rcases mem_union.mp q' with g|g
    · exact (mem_union.mp g).elim (fun a => disjoint_left.mp xy xq (ty a))
        (disjoint_left.mp td qt)
    exact disjoint_left.mp te qt g
  let F := (C c u ∩ Y) ∪ (C c v ∩ Y)
  have fy : F ⊆ Y := union_subset inter_subset_right inter_subset_right
  have pair : P W F [c,c] := (one (h.loc uy)).join (one (h.loc vy))
    (Disjoint.mono inter_subset_left inter_subset_left (h.hd c uv))
  have fr : Disjoint F (C c r) := disjoint_union_left.mpr
    ⟨(h.hd c ur).mono_left inter_subset_left,(h.hd c vr).mono_left inter_subset_left⟩
  have fs : Disjoint F (C c s) := disjoint_union_left.mpr
    ⟨(h.hd c us).mono_left inter_subset_left,(h.hd c vs).mono_left inter_subset_left⟩
  obtain ⟨l,li,sq⟩ := fatSquare h low n (x.join pair (xy.mono_right fy)) w (outsideWin h sx)
    (disjoint_union_left.mpr ⟨xs,fr.mono_right inter_subset_left⟩)
    (disjoint_union_left.mpr ⟨disjoint_sdiff,fs.mono_right sdiff_subset⟩)
    (Disjoint.mono inter_subset_left sdiff_subset (h.hd c rs)) i j
  have thin : (S ∩ C d l) \ C e j ⊆ C c r ∩ T := by
    intro q hq
    obtain ⟨g,ne⟩ := mem_sdiff.mp hq
    obtain ⟨a,dl⟩ := mem_inter.mp g
    obtain ⟨r',q'⟩ := mem_inter.mp a
    exact mem_inter.mpr ⟨r',(mem_union.mp ((mem_union.mp q').resolve_right
      (fun t => ne (ej t)))).resolve_right (fun t => disjoint_left.mp (h.hd d li) dl (di t))⟩
  have incl := union_subset ((union_subset_union (Subset.refl X) fy).trans sub)
    (thin.trans (inter_subset_right.trans (ty.trans (subset_union_right.trans sub))))
  have back := keepGood h n mn miss incl sq (sub (mem_union_right _ zy)) zk
  have zf := (mem_union.mp ((mem_union.mp back).resolve_right (fun g => zt (thin g)))).resolve_left
    (fun g => disjoint_left.mp xy g zy)
  exact (mem_union.mp zf).elim (fun g => zu (mem_inter.mp g).1) (fun g => zv (mem_inter.mp g).1)

theorem mixedClash (h : Counter W C R) (no : Free332 W) (low : Low W) (n : Roles a b c d e)
    (mn : ∀ H, Pivot W R c k H → (G \ C c k).card ≤ (H \ C c k).card)
    (miss : ¬ R c k G) (sub : X ∪ Y ⊆ G) (xy : Disjoint X Y)
    (x : P W X [a,a,b,b]) (y : P W Y [a,a,b,b])
    (single : ∃ t, ∀ i, R c i X ↔ i = t)
    (pair : ∃ u v, u ≠ v ∧ R c u Y ∧ R c v Y) : False := by
  obtain ⟨t,hit⟩ := single
  obtain ⟨u,v,uv,uy,vy⟩ := pair
  have tx := (hit t).mpr rfl
  have kx : ¬ R c k X := fun w => miss ((h.rule _ _).1 _ _ (subset_union_left.trans sub) w)
  have ky : ¬ R c k Y := fun w => miss ((h.rule _ _).1 _ _ (subset_union_right.trans sub) w)
  have kt : k ≠ t := fun eq => kx ((hit _).mpr eq)
  have ku : k ≠ u := fun eq => ky (eq.symm ▸ uy)
  have kv : k ≠ v := fun eq => ky (eq.symm ▸ vy)
  have nt : ¬ R c t Y := fun w => MmsOrientation.intersect (h.rule c t) tx w
    (fun _ _ a b => disjoint_left.mp xy a b)
  have tu : t ≠ u := fun eq => nt (eq.symm ▸ uy)
  have tv : t ≠ v := fun eq => nt (eq.symm ▸ vy)
  obtain ⟨f,_,kf,tf,uf,vf⟩ := missing kt ku kv tu tv uv
  have fx : ¬ R c f X := fun w => tf ((hit _).mp w).symm
  obtain ⟨z,zy,zk,zu,zv⟩ := thirdGood h u v (broadTouch h no n miss ((union_comm Y X).subset.trans sub)
    xy.symm y x)
  have perm : ([0,0,1,1] : List I).Perm [0,1,0,1] := by decide
  have raw : P W Y ([a,b] ++ [a,b]) := y.shuffle (perm.map ![a,b,c,d,e])
  have parts : ∃ T U, T ∪ U ⊆ Y ∧ Disjoint T U ∧ P W T [a,b] ∧ P W U [a,b] ∧ z ∉ T := by
    obtain ⟨T,U,s,o,p,q⟩ := raw.pieces
    by_cases a : z ∈ T
    · exact ⟨U,T,(union_comm U T).subset.trans s,o.symm,q,p,disjoint_left.mp o a⟩
    exact ⟨T,U,s,o,p,q,a⟩
  obtain ⟨T,U,s,o,p,q,zt⟩ := parts
  have r := formBlock h low n mn miss sub xy x p (subset_union_left.trans s) uv uy vy
    uf vf ku.symm kv.symm kf.symm kx zy zk zu zv (fun w => zt (mem_inter.mp w).2)
  have l := formBlock h low n mn miss sub xy x q (subset_union_right.trans s) uv uy vy
    ku.symm kv.symm uf vf kf fx zy zk zu zv (fun w => zk (mem_inter.mp w).1)
  let B := Y ∪ ((C c f ∩ X) ∪ (C c k ∩ X))
  have off : Disjoint (T ∪ (C c f ∩ X)) (U ∪ (C c k ∩ X)) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨o,xy.symm.mono (subset_union_left.trans s) inter_subset_right⟩,
       disjoint_union_right.mpr ⟨xy.mono inter_subset_right (subset_union_right.trans s),
         Disjoint.mono inter_subset_left inter_subset_left (h.hd c kf.symm)⟩⟩
  have bs : Disjoint B (C c t ∩ X) := disjoint_union_left.mpr
    ⟨xy.symm.mono_right inter_subset_right,disjoint_union_left.mpr
      ⟨Disjoint.mono inter_subset_left inter_subset_left (h.hd c tf.symm),
        Disjoint.mono inter_subset_left inter_subset_left (h.hd c kt)⟩⟩
  have sq := guardedBlock h no low n r l off (h.loc tx) bs
    (union_subset (union_subset ((subset_union_left.trans s).trans subset_union_left)
      (subset_union_left.trans subset_union_right))
    (union_subset ((subset_union_right.trans s).trans subset_union_left)
      (subset_union_right.trans subset_union_right)))
  obtain ⟨m,mx,mk,mf,mt⟩ := thirdGood h f t (broadTouch h no n miss sub xy x y)
  have inc : B ∪ (C c t ∩ X) ⊆ G := union_subset
    (union_subset (subset_union_right.trans sub)
      ((union_subset inter_subset_right inter_subset_right).trans (subset_union_left.trans sub)))
    (inter_subset_right.trans (subset_union_left.trans sub))
  have back := keepGood h n mn miss inc sq (sub (mem_union_left _ mx)) mk
  have q' := (mem_union.mp ((mem_union.mp back).resolve_right
    (fun g => mt (mem_inter.mp g).1))).resolve_left (disjoint_left.mp xy mx)
  exact (mem_union.mp q').elim (fun g => mf (mem_inter.mp g).1) (fun g => mk (mem_inter.mp g).1)

theorem chooseSide332 (h : Counter W C R) (no : Free332 W)
    (n : Roles a b c d e) (p : P W T [a,b,c]) (q : P W U [a,b,c])
    (sub : T ∪ U ⊆ G) (tu : Disjoint T U) :
    Square W d e G ∨ Full C R d e T U ∨ Full C R e d U T := by
  by_cases sq : Square W d e G
  · exact .inl sq
  have sp : Spare W d e (univ \ G) := by
    intro S ds w
    apply sq
    apply P.up w
    intro z hz
    by_contra ng
    exact disjoint_left.mp ds (mem_sdiff.mpr ⟨mem_univ _,ng⟩) hz
  have nx : Disjoint (univ \ G) (T ∪ U) := sdiff_disjoint.mono_right sub
  right
  by_contra! neg
  have ten := opposed h n p q sp tu (nx.mono_right subset_union_left)
    (nx.mono_right subset_union_right) neg.1 neg.2
  obtain ⟨_,_,ad,ae,_,_,_,_,_,de⟩ := n
  exact noTen332 h no de ad.symm ae.symm ten

theorem testStock332 (h : Counter W C R) (no : Free332 W) (nf : Low W)
    (n : Roles a b c d e) (t : P W G [a,a,b,b,c,c]) (w : W c S) (gs : Disjoint G S)
    (cost : ∀ V ⊆ S, Square W d e (G ∪ V) → R c k (X ∪ V)) :
    Test R c k X S (C d) (C e) := by
  have perm : ([0,0,1,1,2,2] : List I).Perm [0,1,2,0,1,2] := by decide
  have z : P W G ([a,b,c] ++ [a,b,c]) := t.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,U,sub,tu,p,q⟩ := z.pieces
  rcases chooseSide332 h no n p q sub tu with sq|l|r
  · have base : R c k X := by simpa using cost ∅ (empty_subset _) (by simpa using sq)
    have all (D : I → Finset α) : Many R c k X S D := by
      intro i
      obtain ⟨j,ne⟩ := exists_ne i
      exact ⟨j,ne,(h.rule c k).1 _ _ subset_union_left base⟩
    exact ⟨.inl (all _),.inl ⟨all _,all _⟩⟩
  · exact testFullWide h nf n p q tu w gs sub cost l
  exact swapTest (testFullWide h nf (turnRoles n) q p tu.symm w gs
    ((union_comm U T).subset.trans sub) (fun V v t => cost V v (reverseSquare t)) r)

theorem twoTest (h : Counter W C R) (no : Free332 W) (low : Low W) (n : Roles a b c d e)
    (mn : ∀ H, Pivot W R c k H → (G \ C c k).card ≤ (H \ C c k).card)
    (miss : ¬ R c k G) (sub : X ∪ Y ⊆ G) (xy : Disjoint X Y)
    (x : P W X [a,a,b,b]) (y : P W Y [a,a,b,b])
    (pair : ∃ u v, u ≠ v ∧ R c u Y ∧ R c v Y) :
    Test R c k X (C c k \ G) (C d) (C e) := by
  obtain ⟨u,v,uv,uy,vy⟩ := pair
  have ky : ¬ R c k Y := fun w => miss ((h.rule _ _).1 _ _ (subset_union_right.trans sub) w)
  have ku : k ≠ u := fun eq => ky (eq.symm ▸ uy)
  have kv : k ≠ v := fun eq => ky (eq.symm ▸ vy)
  let F := (C c u ∩ Y) ∪ (C c v ∩ Y)
  have fy : F ⊆ Y := union_subset inter_subset_right inter_subset_right
  have q : P W F [c,c] := (one (h.loc uy)).join (one (h.loc vy))
    (Disjoint.mono inter_subset_left inter_subset_left (h.hd c uv))
  have off : Disjoint (C c k) F := disjoint_union_right.mpr
    ⟨(h.hd c ku).mono_right inter_subset_left,(h.hd c kv).mono_right inter_subset_left⟩
  have inc : X ∪ F ⊆ G := (union_subset_union (Subset.refl X) fy).trans sub
  apply testStock332 h no low n (x.join q (xy.mono_right fy)) (outsideWin h miss)
    (disjoint_sdiff.mono_left inc)
  intro V vs sq
  by_contra hv
  have bad : ¬ R c k (X ∪ F ∪ V) := by
    intro t
    apply hv
    apply (h.rule c k).1 _ _ _ ((mms_self_dual_local (h.rule c k) _).mpr t)
    intro z hz
    obtain ⟨zk,zz⟩ := mem_inter.mp hz
    rcases mem_union.mp zz with g|v
    · exact mem_union_left _ ((mem_union.mp g).resolve_right (disjoint_left.mp off zk))
    exact mem_union_right _ v
  have le := mn _ ⟨d,e,a,b,swapABDE n,sq,bad⟩
  have back := (eq_of_subset_of_card_le
    (show (X ∪ F ∪ V) \ C c k ⊆ G \ C c k by
      intro z hz
      obtain ⟨q,nk⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨inc ((mem_union.mp q).resolve_right fun v =>
        nk (mem_sdiff.mp (vs v)).1),nk⟩) le).symm.subset
  obtain ⟨z,zy,zk,zu,zv⟩ := thirdGood h u v (broadTouch h no n miss ((union_comm Y X).subset.trans sub)
    xy.symm y x)
  have q := (mem_sdiff.mp (back (mem_sdiff.mpr ⟨sub (mem_union_right _ zy),zk⟩))).1
  have zf := (mem_union.mp ((mem_union.mp q).resolve_right fun v =>
    zk (mem_sdiff.mp (vs v)).1)).resolve_left (disjoint_left.mp xy.symm zy)
  exact (mem_union.mp zf).elim (fun g => zu (mem_inter.mp g).1) (fun g => zv (mem_inter.mp g).1)

theorem noPivot332 (h : Counter W C R) (no : Free332 W) (low : Low W)
    (init : Pivot W R c k G) : False := by
  obtain ⟨H,hh,lo⟩ := exists_min_image ((univ : Finset (Finset α)).filter (Pivot W R c k))
    (fun s => (s \ C c k).card) ⟨G,mem_filter.mpr ⟨mem_univ _,init⟩⟩
  have mn := fun J (q : Pivot W R c k J) => lo J (mem_filter.mpr ⟨mem_univ _,q⟩)
  obtain ⟨a,b,d,e,n,sq,miss⟩ := (mem_filter.mp hh).2
  have perm : ([0,0,0,0,1,1,1,1] : List I).Perm [0,0,1,1,0,0,1,1] := by decide
  have w : P W H ([a,a,b,b] ++ [a,a,b,b]) := P.shuffle sq (perm.map ![a,b,c,d,e])
  obtain ⟨X,Y,s,o,x,y⟩ := w.pieces
  have rev := (union_comm Y X).subset.trans s
  have xg := subset_union_left.trans s
  have yg := subset_union_right.trans s
  rcases oneOrTwo h low n x with px|lx <;> rcases oneOrTwo h low n y with py|ly
  · exact clash h o (disjoint_sdiff.mono_left xg) (disjoint_sdiff.mono_left yg)
      (twoTest h no low n mn miss s o x y py) (twoTest h no low n mn miss rev o.symm y x px)
  · exact mixedClash h no low n mn miss rev o.symm y x ly px
  · exact mixedClash h no low n mn miss s o x y lx py
  obtain ⟨i,_,p⟩ := testSingle h low n miss xg x lx 0
  obtain ⟨j,ji,q⟩ := testSingle h low n miss yg y ly i
  apply MmsOrientation.intersect (h.rule c k) p q
  intro z _ f g
  rcases mem_union.mp f with u|u <;> rcases mem_union.mp g with v|v
  · exact disjoint_left.mp o u v
  · exact (mem_sdiff.mp (mem_inter.mp v).1).2 (xg u)
  · exact (mem_sdiff.mp (mem_inter.mp u).1).2 (yg v)
  exact disjoint_left.mp (h.hd d ji) (mem_inter.mp v).2 (mem_inter.mp u).2

theorem excludeExtra332 (h : Counter (Accepts R) C R) (no : Free332 (Accepts R))
    (ab : a ≠ b) (p : Extra (Accepts R) a b) : False := by
  have low : Low (Accepts R) := by
    intro M hi
    exact endgame h no hi
  obtain ⟨c,ca,cb,w⟩ := p
  have fill : ∀ a b c : Fin 5, ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d := by decide
  obtain ⟨d,ad,bd,cd⟩ := fill a b c
  obtain ⟨e,_,ae,be,ce,de⟩ := missing ab ca.symm ad cb.symm bd cd
  have raw : P (Accepts R) univ ([a,a,a,a,b,b,b,b] ++ [c]) := w
  obtain ⟨X,Y,_,xy,sq,z⟩ := raw.pieces
  obtain ⟨S,sy,⟨k,hit⟩,_,_⟩ := (show mms_pack_slots (Accepts R) ∅ Y [(c,false)] from z)
  have miss : ¬ R c k X := fun u => MmsOrientation.intersect (h.rule c k) u hit
    (fun _ _ g v => disjoint_left.mp xy g (sy v))
  exact noPivot332 h no low (G := X) (c := c) (k := k)
    ⟨a,b,d,e,⟨ab,ca.symm,ad,ae,cb.symm,bd,be,cd,ce,de⟩,sq,miss⟩

theorem shapeOfFive (h : Counter (Accepts R) C R) : Goal (Accepts R) := by
  by_contra no
  have n : Roles 0 1 2 3 4 := by unfold Roles; decide
  have sq := squareOf222 h (switchRows n) (get222 h (switchRows n))
  rcases eitherExtra h n sq with x|x
  · exact excludeExtra332 h no (by decide) x
  exact excludeExtra332 h no (by decide) x

end
end MmsSpares

open MmsSpares MmsNext MmsGuard MmsCube Finset in
theorem mms_five_or_three_three_two {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun t => (t,false)) ∨
    ∃ x y z : Fin 5, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      mms_pack_slots W ∅ Finset.univ ([x,x,x,y,y,y,z,z].map fun t => (t,false)) := by
  by_cases r : P (Accepts R) univ [0,1,2,3,4]
  · exact .inl (shrinkAccepted hr ok _ r)
  have h : Counter (Accepts R) C R := ⟨hd,hr,fun _ j _ _ w => ⟨j,w⟩,r⟩
  obtain ⟨i,j,k,ij,ik,jk,p⟩ := shapeOfFive h
  exact .inr ⟨i,j,k,ij,ik,jk,shrinkAccepted hr ok [i,i,i,j,j,j,k,k] p⟩
