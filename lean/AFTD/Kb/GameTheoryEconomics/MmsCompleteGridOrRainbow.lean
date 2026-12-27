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
import AFTD.Kb.GameTheoryEconomics.MmsDenseGridOfFiveFour
import AFTD.Kb.GameTheoryEconomics.MmsFiveOrThreePairs

/-!
# mms_complete_grid_or_rainbow

Topic: fair_division   Node: c313b5f62822

Provenance: helper lemma. OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/density.md and full_grid.md, experiments 83569, 83623 and 83626. Builds on the structural pair argument and subadditive_half_mms_five_pair.

On a finite set each of five rows has five internally disjoint classes, each equipped with a monotone self-dual rule. A win is an accepted subset of one class. Suppose every win has at least three goods. Then either there are mutually disjoint wins for the five rows, or there are at least forty-two goods and two distinct rows with all twenty-five intersections of their classes nonempty.
-/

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

theorem targetCellsAB (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (x : P W X [a,b])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (ar : Edge C R d e T U) (i j : I) : ∃ z ∈ U, z ∈ C d i ∧ z ∈ C e j := by
  by_contra! missing
  have pos : R d i T := by
    apply (h.rule _ _).1 _ _ _ ((mms_self_dual_local (h.rule d i) _).mpr (ar.1 i j))
    intro z hz
    obtain ⟨zi,zz⟩ := mem_inter.mp hz
    exact (mem_union.mp zz).resolve_right fun w =>
      missing z (mem_inter.mp w).1 zi (mem_inter.mp w).2
  have rev := allArrows (i := 0) (j := i) h (turnRoles n) q p x tu.symm xu xt
    (fun k _ => h.cover n q (h.loc pos) (tu.symm.mono_right inter_subset_right)
      subset_union_left (fun _ hz _ => mem_union_right _ (mem_inter.mpr (mem_inter.mp hz).symm)))
  have sq := splice h tu ar ⟨rev.2,rev.1⟩
  exact mixed h n x _ (disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨xt,xu⟩,xt⟩) sq

omit [Fintype α] in
theorem cardPacked (small : ∀ i S, W i S → 3 ≤ S.card) {l : List I}
    (p : P W X l) : l.length * 3 ≤ X.card := by
  induction l generalizing X with
  | nil => simp
  | cons i l ih =>
    obtain ⟨Y,ys,w,_,rest⟩ := p
    have q := ih (X := X \ Y) rest
    rw [card_sdiff_of_subset ys] at q
    have q1 := card_le_card ys
    have q2 := small i Y w
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem extendTriple (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ d e, Roles a b c d e := by
  have fill : ∀ a b c : Fin 5, ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d := by decide
  obtain ⟨d,ad,bd,cd⟩ := fill a b c
  obtain ⟨e,_,ae,be,ce,de⟩ := missing ab ac ad bc bd cd
  exact ⟨d,e,ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩


def SmallSource (C : I → I → Finset α) (R : I → I → Finset α → Prop)
    (d e : I) (T : Finset α) : Prop :=
  T.card ≤ 10 ∧ (∀ i, (T ∩ C d i).card ≤ 2) ∧ ∀ i j, R d i (T ∪ C e j)

theorem gridRow (h : Counter W C R) (g : GridOn C d e U) (i : I) :
    5 ≤ (U ∩ C d i).card := by
  have cells (j) (_ : j ∈ (univ : Finset I)) : 1 ≤ ((U ∩ C d i) ∩ C e j).card := by
    obtain ⟨z,s,x,y⟩ := g i j
    exact card_pos.mpr ⟨z,mem_inter.mpr ⟨mem_inter.mpr ⟨s,x⟩,y⟩⟩
  simpa [I] using countDisjoint (h.hd e) _ cells

theorem sourceOfGrid (h : Counter W C R) (small : ∀ i S, W i S → 3 ≤ S.card)
    (tu : Disjoint T U) (size : (T ∪ U).card ≤ 35) (g : GridOn C d e U)
    (ar : Edge C R d e T U) : SmallSource C R d e T := by
  have big := countGrid h g
  have sz := size
  rw [card_union_of_disjoint tu] at sz
  refine ⟨by omega,?_,fun i j =>
    (h.rule d i).1 _ _ (union_subset_union (Subset.refl _) inter_subset_right) (ar.1 i j)⟩
  let F := T ∪ U
  have seven (i : I) : 7 ≤ (F ∩ C d i).card := by
    let L := C d i ∩ (T ∪ (U ∩ C e 0))
    have three : 3 ≤ L.card := small _ _ (h.loc (ar.1 i 0))
    have sub : L ⊆ F ∩ C d i :=
      subset_inter (inter_subset_right.trans (union_subset_union (Subset.refl _) inter_subset_left))
        inter_subset_left
    have cells (j) (hj : j ∈ (univ : Finset I).erase 0) :
        1 ≤ (((F ∩ C d i) \ L) ∩ C e j).card := by
      obtain ⟨z,u,x,y⟩ := g i j
      refine card_pos.mpr ⟨z,mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr
        ⟨mem_union_right _ u,x⟩,?_⟩,y⟩⟩
      intro q
      exact (mem_union.mp (mem_inter.mp q).2).elim (disjoint_left.mp tu.symm u)
        (fun a => disjoint_left.mp (h.hd e (mem_erase.mp hj).1) y (mem_inter.mp a).2)
    have four : 4 ≤ ((F ∩ C d i) \ L).card := by
      simpa [I] using countDisjoint (h.hd e) _ cells
    rw [card_sdiff_of_subset sub] at four
    omega
  intro i
  have others (j) (hj : j ∈ (univ : Finset I).erase i) :
      7 ≤ ((F \ (F ∩ C d i)) ∩ C d j).card := by
    apply (seven j).trans
    apply card_le_card
    intro x hx
    obtain ⟨xf,xj⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨xf,fun q =>
      disjoint_left.mp (h.hd d (mem_erase.mp hj).1) xj (mem_inter.mp q).2⟩,xj⟩
  have rest : 28 ≤ (F \ (F ∩ C d i)).card := by
    simpa [I] using countDisjoint (h.hd d) _ others
  have bound : F.card ≤ 35 := size
  rw [card_sdiff_of_subset inter_subset_left] at rest
  have atmost : (F ∩ C d i).card ≤ 7 := by omega
  unfold F at atmost
  rw [union_inter_distrib_right,card_union_of_disjoint
    (tu.mono inter_subset_left inter_subset_left)] at atmost
  have := gridRow h g i
  omega

theorem sharedSource (h : Counter W C R)
    (t : SmallSource C R d e T) (u : SmallSource C R d e U) : 5 ≤ (T ∩ U).card := by
  have avoid (M : Finset α) (i r : I) (few : (M ∩ C d i).card ≤ 2) :
      ∃ j, j ≠ r ∧ Disjoint (M ∩ C d i) (C e j) := by
    by_contra! no
    have each (j) (hj : j ∈ (univ : Finset I).erase r) :
        1 ≤ ((M ∩ C d i) ∩ C e j).card := by
      obtain ⟨z,x,y⟩ := not_disjoint_iff.mp (no j (mem_erase.mp hj).1)
      exact card_pos.mpr ⟨z,mem_inter.mpr ⟨x,y⟩⟩
    have bound : 4 ≤ (M ∩ C d i).card := by
      simpa [I] using countDisjoint (h.hd e) _ each
    omega
  have hit (i) (_ : i ∈ (univ : Finset I)) : 1 ≤ ((T ∩ U) ∩ C d i).card := by
    obtain ⟨j,_,uj⟩ := avoid U i 0 (u.2.1 i)
    obtain ⟨k,ne,tk⟩ := avoid T i j (t.2.1 i)
    by_contra no
    apply MmsOrientation.intersect (h.rule d i) (t.2.2 i j) (u.2.2 i k)
    intro z zi z1 z2
    rcases mem_union.mp z1 with zt|zj <;> rcases mem_union.mp z2 with zu|zk
    · exact no (card_pos.mpr ⟨z,mem_inter.mpr ⟨mem_inter.mpr ⟨zt,zu⟩,zi⟩⟩)
    · exact disjoint_left.mp tk (mem_inter.mpr ⟨zt,zi⟩) zk
    · exact disjoint_left.mp uj (mem_inter.mpr ⟨zu,zi⟩) zj
    exact disjoint_left.mp (h.hd e ne) zk zj
  simpa [I] using countDisjoint (h.hd d) _ hit


omit [Fintype α] in
theorem bigSlot (p : P W U [a,b,c]) (large : 25 ≤ U.card) :
    ∃ i j k : I, ([a,b,c] : List I).Perm [i,j,k] ∧
    ∃ Z Y : Finset α, Z ∪ Y ⊆ U ∧ Disjoint Z Y ∧
      P W Z [i] ∧ P W Y [j,k] ∧ 5 ≤ Z.card := by
  obtain ⟨A,as',w,_,B,bs,y,_,rest⟩ := p
  let L := (U \ A) \ B
  have r : P W L [c] := rest
  have bu := bs.trans sdiff_subset
  have lu : L ⊆ U := sdiff_subset.trans sdiff_subset
  have ab : Disjoint A B := disjoint_sdiff.mono_right bs
  have al : Disjoint A L := disjoint_sdiff.mono_right sdiff_subset
  have bl : Disjoint B L := disjoint_sdiff
  by_cases g : 5 ≤ A.card
  · exact ⟨a,b,c,.refl _,A,B ∪ L,union_subset as' (union_subset bu lu),
      disjoint_union_right.mpr ⟨ab,al⟩,one w,(one y).join r bl,g⟩
  by_cases q : 5 ≤ B.card
  · exact ⟨b,a,c,List.Perm.swap b a [c],B,A ∪ L,union_subset bu (union_subset as' lu),
      disjoint_union_right.mpr ⟨ab.symm,bl⟩,one y,(one w).join r al,q⟩
  have perm : ([0,1,2] : List I).Perm [2,0,1] := by decide
  refine ⟨c,a,b,perm.map ![a,b,c,a,b],L,A ∪ B,union_subset lu (union_subset as' bu),
    disjoint_union_right.mpr ⟨al.symm,bl.symm⟩,r,(one w).join (one y) ab,?_⟩
  unfold L
  rw [card_sdiff_of_subset bs,card_sdiff_of_subset as']
  omega

def BothCuts (W : I → Finset α → Prop) (C : I → I → Finset α)
    (R : I → I → Finset α → Prop) (a b c d e : I) (G : Finset α) : Prop :=
  ∀ T U, T ∪ U ⊆ G → Disjoint T U → P W T [a,b,c] → P W U [a,b,c] →
   (GridOn C d e U ∧ Edge C R d e T U) ∨ (GridOn C d e T ∧ Edge C R d e U T)

theorem turnCut (h : Counter W C R) (small : ∀ i S, W i S → 3 ≤ S.card)
    (both : BothCuts W C R a b c d e G) (sz : G.card ≤ 35)
    (sub : T ∪ U ⊆ G) (tu : Disjoint T U) (t : P W T [a,b,c]) (u : P W U [a,b,c])
    (g : GridOn C d e U) (ar : Edge C R d e T U) : False := by
  have s := sourceOfGrid h small tu ((card_le_card sub).trans sz) g ar
  obtain ⟨i,j,k,perm,Z,Y,zy,zY,z,y,big⟩ := bigSlot u (countGrid h g)
  have pp : P W T ([i] ++ [j,k]) := t.shuffle perm
  obtain ⟨S,V,sv,sV,w,v⟩ := pp.pieces
  have st := subset_union_left.trans sv
  have vt := subset_union_right.trans sv
  have zu := subset_union_left.trans zy
  have yu := subset_union_right.trans zy
  have sy := tu.mono st yu
  have zv := tu.symm.mono zu vt
  have off : Disjoint (S ∪ Y) (Z ∪ V) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨tu.mono st zu,sV⟩,
      disjoint_union_right.mpr ⟨zY.symm,tu.symm.mono yu vt⟩⟩
  have tg := subset_union_left.trans sub
  have ug := subset_union_right.trans sub
  have sub' := union_subset (union_subset (st.trans tg) (yu.trans ug))
    (union_subset (zu.trans ug) (vt.trans tg))
  have vsize : 6 ≤ V.card := cardPacked small v
  rcases both _ _ sub' off ((w.join y sy).shuffle perm.symm) ((z.join v zv).shuffle perm.symm)
    with ⟨cells,edge⟩|⟨cells,edge⟩
  · have s' := sourceOfGrid h small off ((card_le_card sub').trans sz) cells edge
    have five : 5 ≤ S.card := (sharedSource h s s').trans (card_le_card (by
      intro x hx
      obtain ⟨xt,xy⟩ := mem_inter.mp hx
      exact (mem_union.mp xy).resolve_right (disjoint_left.mp (tu.mono_right yu) xt)))
    have num := (card_le_card sv).trans s.1
    rw [card_union_of_disjoint sV] at num
    omega
  have num := (sourceOfGrid h small off.symm (by
    rw [union_comm]; exact (card_le_card sub').trans sz) cells edge).1
  rw [card_union_of_disjoint zv] at num
  omega

theorem sixSize (h : Counter W C R) (small : ∀ i S, W i S → 3 ≤ S.card)
    (both : BothCuts W C R a b c d e G)
    (p : P W G [a,b,c,a,b,c]) : 36 ≤ G.card ∧ ∃ S ⊆ G, GridOn C d e S := by
  have pp : P W G ([a,b,c] ++ [a,b,c]) := p
  obtain ⟨T,U,sub,tu,t,u⟩ := pp.pieces
  rcases both T U sub tu t u with ⟨g,ar⟩|⟨g,ar⟩
  · exact ⟨Nat.le_of_not_gt fun lt => turnCut h small both (by omega) sub tu t u g ar,
      U,subset_union_right.trans sub,g⟩
  rw [union_comm] at sub
  exact ⟨Nat.le_of_not_gt fun lt => turnCut h small both (by omega) sub tu.symm u t g ar,
    T,subset_union_right.trans sub,g⟩


def RichGrid (C : I → I → Finset α) := 42 ≤ Fintype.card α ∧
    ∃ d e, d ≠ e ∧ GridOn C d e univ

theorem yieldGrid (h : Counter W C R) (small : ∀ i S, W i S → 3 ≤ S.card)
    (de : d ≠ e) (both : BothCuts W C R a b c d e G)
    (p : P W G [a,b,c,a,b,c]) (off : Disjoint G X) (x : P W X [i,j]) :
    RichGrid C := by
  obtain ⟨num,S,ss,g⟩ := sixSize h small both p
  have sx : 6 ≤ X.card := cardPacked small x
  have bound := card_le_univ (G ∪ X)
  rw [card_union_of_disjoint off] at bound
  refine ⟨by omega,d,e,de,fun i j => ?_⟩
  obtain ⟨z,_,w⟩ := g i j
  exact ⟨z,mem_univ _,w⟩

theorem wideEight (h : Counter W C R) (small : ∀ i S, W i S → 3 ≤ S.card)
    (eight : EightTriple W) : RichGrid C := by
  by_cases g : Goal W
  · obtain ⟨a,b,c,ab,ac,bc,p⟩ := g
    obtain ⟨d,e,n⟩ := extendTriple ab ac bc
    have perm : ([0,0,0,1,1,1,2,2] : List I).Perm [0,1,2,0,1,2,0,1] := by decide
    have s : P W univ ([a,b,c,a,b,c] ++ [a,b]) := p.shuffle (perm.map ![a,b,c,d,e])
    obtain ⟨G,X,_,off,q,x⟩ := s.pieces
    have de : d ≠ e := n.2.2.2.2.2.2.2.2.2
    refine yieldGrid h small de ?_ q off x
    intro T U tu sep t u
    have xt := off.symm.mono_right (subset_union_left.trans tu)
    have xu := off.symm.mono_right (subset_union_right.trans tu)
    rcases orient332 h n t u x sep xt xu with ar|ar
    · exact .inl ⟨targetCellsAB h n t u x sep xt xu ar,ar⟩
    exact .inr ⟨targetCellsAB h n u t x sep.symm xu xt ar,ar⟩
  have low : Low W := fun _ x => endgame h g x
  obtain ⟨a,b,c,ab,ac,bc,p⟩ := eight
  have p := p.resolve_right (fun r => g ⟨a,b,c,ab,ac,bc,r⟩)
  obtain ⟨d,e,n⟩ := extendTriple ab ac bc
  have perm : ([0,0,0,0,1,1,2,2] : List I).Perm [0,1,2,0,1,2,0,0] := by decide
  have s : P W univ ([a,b,c,a,b,c] ++ [a,a]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨G,X,_,off,q,x⟩ := s.pieces
  have de : d ≠ e := n.2.2.2.2.2.2.2.2.2
  refine yieldGrid h small de ?_ q off x
  intro T U tu sep t u
  have xt := off.symm.mono_right (subset_union_left.trans tu)
  have xu := off.symm.mono_right (subset_union_right.trans tu)
  rcases orient422 low h n t u x sep xt xu with ar|ar
  · exact .inl ⟨targetCells low h n t u x sep xt xu ar,ar⟩
  exact .inr ⟨targetCells low h n u t x sep.symm xu xt ar,ar⟩

theorem widePairs (h : Counter W C R) (loc : Localized W C R)
    (small : ∀ i S, W i S → 3 ≤ S.card) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : P W univ [a,a,b,b,c,c]) : RichGrid C := by
  by_cases eight : EightTriple W
  · exact wideEight h small eight
  obtain ⟨d,e,n⟩ := extendTriple ab ac bc
  have sq := squareOf222 h n p
  have de : d ≠ e := n.2.2.2.2.2.2.2.2.2
  have big : Wide C 30 := by
    rcases disjointPairs h (rotatingRows n) sq with w|w
    · exact fromNine (G := univ) h eight loc (.inl w) de
    exact fromNine (G := univ) h eight loc (.inl w) bc
  obtain ⟨i,j,ij,S,s,few⟩ := big
  have bound := countGrid h s
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at few
  refine ⟨by omega,i,j,ij,fun k l => ?_⟩
  obtain ⟨z,_,w⟩ := s k l
  exact ⟨z,mem_univ _,w⟩
end
end MmsSpares

open MmsNext MmsGuard MmsCube MmsSpares Finset

theorem mms_complete_grid_or_rainbow {m : ℕ}
    {C : Fin 5 → Fin 5 → Finset (Fin m)} {R : Fin 5 → Fin 5 → Finset (Fin m) → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (small : ∀ i j S, S ⊆ C i j → R i j S → 3 ≤ S.card) :
    let W := fun i S => ∃ j, S ⊆ C i j ∧ R i j S
    mms_pack_slots W ∅ Finset.univ [(0,false),(1,false),(2,false),(3,false),(4,false)] ∨
    42 ≤ m ∧ ∃ a b : Fin 5, a ≠ b ∧ ∀ i j, ¬ Disjoint (C a i) (C b j) := by
  intro W
  apply or_iff_not_imp_left.mpr
  intro no
  have h : Counter W C R := ⟨hd,hr,fun _ j _ s w => ⟨j,s,w⟩,no⟩
  obtain ⟨a,b,c,ab,ac,bc,p⟩ := (mms_five_or_three_pairs hd hr).resolve_left no
  obtain ⟨num,d,e,de,g⟩ :=
    widePairs h (fun _ _ x => x) (fun i S ⟨j,s,r⟩ => small i j S s r) ab ac bc p
  refine ⟨by simpa using num,d,e,de,fun i j => ?_⟩
  obtain ⟨z,_,w⟩ := g i j
  exact not_disjoint_iff.mpr ⟨z,w⟩
