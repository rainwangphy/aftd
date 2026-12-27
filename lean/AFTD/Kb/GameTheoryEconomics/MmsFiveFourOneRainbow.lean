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
import AFTD.Kb.GameTheoryEconomics.MmsSquareWithSpareToNine

/-!
# mms_five_four_one_rainbow

Topic: fair_division   Node: 6a0b150c377e

Provenance: helper lemma. OP-4106, IN-3036. Step towards subadditive_half_mms_five. See state/campaigns/subadditive_half_mms_five/no_high.md. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. Extends the earlier strict exchange and the two-versus-four transfer.

On a finite set each of five rows has five internally disjoint classes with monotone self-dual rules. Wins are the accepted subsets of individual classes. If there is a disjoint packing with multiplicities 5,4,1 or 4,3,2 on three distinct rows, or 3,2,2,1 on four distinct rows, there are disjoint wins for all five rows.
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

theorem labelOrSquare (h : Counter W C R) (n : Roles a b c d e)
    (w : P W G [a,a,b,b,c,c]) (i : I) (miss : ¬ R d i G) :
    Square W d e G := by
  have perm : ([0,0,1,1,2,2] : List I).Perm [0,1,2,0,1,2] := by decide
  have r : P W G ([a,b,c] ++ [a,b,c]) := w.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,U,sub,tu,t,u⟩ := r.pieces
  by_contra no
  have sp : Spare W d e (univ \ G) := by
    intro S ds p
    apply no
    apply P.up p
    intro z hz
    by_contra ng
    exact disjoint_left.mp ds (mem_sdiff.mpr ⟨mem_univ _,ng⟩) hz
  have rev (j) : ¬ Arrow C R d e T U i j := fun hit =>
    miss ((h.rule d i).1 _ _ ((union_subset_union (Subset.refl _) inter_subset_left).trans sub) hit)
  have fwd (j) : ¬ Arrow C R d e U T i j := fun hit =>
    miss ((h.rule d i).1 _ _ ((union_subset_union (Subset.refl _) inter_subset_left).trans
      ((union_comm U T).subset.trans sub)) hit)
  have nt : Disjoint (univ \ G) T := sdiff_disjoint.mono_right (subset_union_left.trans sub)
  have nu : Disjoint (univ \ G) U := sdiff_disjoint.mono_right (subset_union_right.trans sub)
  obtain ⟨k,_,arrow⟩ := push h n t sp tu.symm nu nt (reverseAll h n t u tu (rev 0))
  have dp := allBut (S := T ∪ (U ∩ C e k)) h i (reverseAll h n u t tu.symm (fwd k))
  have ep := allBut (S := U ∪ (T ∩ C d i)) h k (fun l ne => step h n u tu.symm nu.symm arrow ne)
  have off : Disjoint ((T ∪ (U ∩ C e k)) \ C d i) ((U ∪ (T ∩ C d i)) \ C e k) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨l,nd⟩ := mem_sdiff.mp hx
    obtain ⟨r,ne⟩ := mem_sdiff.mp hy
    exact disjoint_left.mp tu
      ((mem_union.mp l).resolve_right fun z => ne (mem_inter.mp z).2)
      ((mem_union.mp r).resolve_right fun z => nd (mem_inter.mp z).2)
  apply no
  apply (dp.join ep off).up
  exact union_subset (sdiff_subset.trans
    ((union_subset_union (Subset.refl _) inter_subset_left).trans sub))
    (sdiff_subset.trans ((union_subset_union (Subset.refl _) inter_subset_left).trans
      ((union_comm U T).subset.trans sub)))

theorem fullOffTwo (h : Counter W C R) (n : Roles a b c d e)
    (w : P W G [a,a,b,b,c,c]) (x : P W X [a,a]) (off : Disjoint X G) (i : I) :
    R d i G := by
  by_contra no
  exact no442 h (rotatingRows n) ((labelOrSquare h n w i no).join x off.symm)

theorem pairOrFour (h : Counter W C R) (n : Roles a b c d e)
    (w : P W G [b,b,c,c]) (off : Disjoint S G) (hit : R d i S)
    (few : ¬ P W G [a,a]) : P W (G ∪ S) [a,a,a,a] := by
  have no2 : ¬ P W (univ \ (univ \ G)) (List.replicate 2 a) := by
    intro z
    exact few (z.up (by simp))
  by_contra no
  have no4 : ¬ P W (univ \ (univ \ (G ∪ S))) (List.replicate 4 a) := by
    intro z
    exact no (z.up (by simp))
  obtain ⟨K,hk,f,_⟩ := hits (m := 4) h a _ rfl no2
  obtain ⟨L,hl,_,u⟩ := hits (m := 2) h a _ rfl no4
  have lc : 2 ≤ (K \ L).card := by
    have := le_card_sdiff L K
    omega
  have v : P W ((univ \ G) \ L.biUnion (C a)) (List.replicate 2 a) := by
    apply reps.mpr
    apply pick (fun k => C a k ∩ (univ \ G)) lc
      (fun _ _ z => Disjoint.mono inter_subset_left inter_subset_left (h.hd a z))
    · exact fun k kh => h.loc (f k (mem_sdiff.mp kh).1)
    intro k kh
    refine subset_sdiff.mpr ⟨inter_subset_right,disjoint_left.mpr ?_⟩
    intro z hz zy
    obtain ⟨j,hj,hzj⟩ := mem_biUnion.mp zy
    exact disjoint_left.mp (h.hd a (show k ≠ j from fun eq => (mem_sdiff.mp kh).2 (eq ▸ hj)))
      (mem_inter.mp hz).1 hzj
  have sep : Disjoint (L.biUnion (C a) ∩ (univ \ (G ∪ S))) (G ∪ S) :=
    sdiff_disjoint.mono_left inter_subset_right
  have active := fullOffTwo h n (u.join w (sep.mono_right subset_union_left)) v
    (disjoint_union_right.mpr ⟨sdiff_disjoint.mono_right inter_subset_left,
      sdiff_disjoint.mono_left sdiff_subset⟩) i
  have away := disjoint_union_right.mpr ⟨(sep.mono_right subset_union_right).symm,off⟩
  exact MmsOrientation.intersect (h.rule d i) hit active
    (fun _ _ x y => disjoint_left.mp away x y)

def InClass (W : I → Finset α → Prop) (C : I → I → Finset α)
    (R : I → I → Finset α → Prop) : Prop :=
  ∀ i X, W i X → ∃ j, X ⊆ C i j ∧ R i j X

theorem highSlice (h : Counter W C R) (n : Roles a b c d e)
    (loc : InClass W C R) (mn : ∀ H ⊆ G, High W H → G ⊆ H)
    (x : P W X [b,b]) (y : P W Y [a,a]) (xy : Disjoint X Y)
    (s : P W S [a,a,a,b,b,c]) (off : Disjoint (X ∪ Y) S) (inc : (X ∪ Y) ∪ S ⊆ G) :
    1 ≤ (touch (C d) X).card ∧ (touch (C d) (X ∪ Y)).card ≤ 2 := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have r : Roles d a b c e := ⟨ad.symm,bd.symm,cd.symm,de,ab,ac,ae,bc,be,ce⟩
  have p : P W S ([a,a,a,b,b] ++ [c]) := s
  obtain ⟨M,V,sub,mv,m,v⟩ := p.pieces
  obtain ⟨D,ds,win,_,_⟩ := (show mms_pack_slots W ∅ V [(c,false)] from v)
  obtain ⟨k,_,hit⟩ := loc c _ win
  have vsub := subset_union_right.trans sub
  have msub := subset_union_left.trans sub
  have two : P W (X ∪ Y) [d,d] := by
    by_contra few
    have q := pairOrFour h r ((y.join x xy.symm).up (union_comm Y X).subset)
      (off.symm.mono_left vsub) ((h.rule c k).1 _ _ ds hit) few
    have sp := disjoint_union_left.mpr ⟨off.mono_right msub,mv.symm⟩
    have incl : (X ∪ Y ∪ V) ∪ M ⊆ G := by
      rw [union_assoc,union_comm V M]
      exact (union_subset_union (Subset.refl _) sub).trans inc
    obtain ⟨H,sm,hH⟩ := down432 h r ((q.join m sp).up incl)
    exact sm.2 (mn H sm.1 hH)
  constructor
  · by_contra! few
    have low : touch (C d) X = ∅ := card_eq_zero.mp (by omega)
    have onlyY : P W Y [d,d] := by
      obtain ⟨A,sa,wa,da,B,sb,wb,_,_⟩ :=
        (show mms_pack_slots W ∅ (X ∪ Y) [(d,false),(d,false)] from two)
      have go (T : Finset α) (w : W d T) (t : T ⊆ X ∪ Y) : T ⊆ Y := by
        obtain ⟨i,ti,_⟩ := loc d _ w
        intro z hz
        exact (mem_union.mp (t hz)).resolve_left fun xx =>
          notMem_empty i (low ▸ (touched.mpr (not_disjoint_iff.mpr ⟨z,ti hz,xx⟩)))
      exact ⟨A,go _ wa sa,wa,da,B,subset_sdiff.mpr ⟨go _ wb (sb.trans sdiff_subset),(subset_sdiff.mp sb).2⟩,wb,by simp [mms_pack_slots]⟩
    have per : ([1,1,3,3,0,0,0,1,1] : List I).Perm [1,1,1,1,0,0,0,3,3] := by decide
    have r' : Roles b a d c e := ⟨ab.symm,bd,bc,be,ad,ac,ae,cd.symm,de,ce⟩
    have big := (((x.join onlyY xy).join m (off.mono_right msub)).up
      ((union_subset_union (Subset.refl _) msub).trans inc)).shuffle (per.map ![a,b,c,d,e])
    obtain ⟨H,sm,hH⟩ := down432 h r' big
    exact sm.2 (mn H sm.1 hH)
  obtain ⟨A,sa,wa,da,B,sb,wb,_,_⟩ :=
    (show mms_pack_slots W ∅ (X ∪ Y) [(d,false),(d,false)] from two)
  obtain ⟨i,ai,_⟩ := loc d _ wa
  obtain ⟨j,bj,_⟩ := loc d _ wb
  have subAB := union_subset sa (sb.trans sdiff_subset)
  have keep : P W (A ∪ B) [d,d] := ⟨A,subset_union_left,wa,da,B,subset_sdiff.mpr ⟨subset_union_right,(subset_sdiff.mp sb).2⟩,wb,by simp [mms_pack_slots]⟩
  have order : ([3,3,0,0,0,1,1,2] : List I).Perm [0,0,0,1,1,3,3,2] := by decide
  have roles : Roles a b d c e := ⟨ab,ad,ac,ae,bd,bc,be,cd.symm,de,ce⟩
  have back := mn _ ((union_subset_union subAB (Subset.refl _)).trans inc)
    (from3221 h roles ((keep.join s (off.mono_left subAB)).shuffle (order.map ![a,b,c,d,e])))
  have cov : X ∪ Y ⊆ ({i,j} : Finset I).biUnion (C d) := by
    have cut : X ∪ Y ⊆ A ∪ B := fun _ hz =>
      (mem_union.mp (back (inc (mem_union_left _ hz)))).resolve_right (disjoint_left.mp off hz)
    exact cut.trans (union_subset (ai.trans (subset_biUnion_of_mem _ (by simp)))
      (bj.trans (subset_biUnion_of_mem _ (by simp))))
  exact (card_le_card (thin (h.hd d) cov)).trans
    ((card_insert_le _ _).trans (by simp))


theorem noHigh (h : Counter W C R) (loc : InClass W C R) : Low W := by
  intro G init
  obtain ⟨M,mg,lo⟩ := exists_min_image ((univ : Finset (Finset α)).filter (High W)) Finset.card
    ⟨_,mem_filter.mpr ⟨mem_univ _,init⟩⟩
  have mn : ∀ H ⊆ M, High W H → M ⊆ H := fun H sub hh =>
    (eq_of_subset_of_card_le sub (lo H (mem_filter.mpr ⟨mem_univ _,hh⟩))).symm.subset
  obtain ⟨a,b,c,d,e,n,p⟩ := (mem_filter.mp mg).2
  have perm : ([0,0,0,0,0,1,1,1,1,2] : List I).Perm [1,1,1,1,2,0,0,0,0,0] := by decide
  have raw : P W M ([b,b] ++ ([b,b,c] ++ List.replicate 5 a)) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨X,Y,sub,xy,x,y⟩ := raw.pieces
  obtain ⟨Z,B,zb,sep,z,bp⟩ := y.pieces
  obtain ⟨f,w,s,fd⟩ := reps.mp bp
  have inc : univ.biUnion f ⊆ B := biUnion_subset.mpr fun t _ => s t
  have bs := subset_union_right.trans zb
  have zs := subset_union_left.trans zb
  have side (L : Finset (Fin 5)) (l : L.card = 2) :
      1 ≤ (touch (C d) X).card ∧ (touch (C d) (L.biUnion f ∪ X)).card ≤ 2 := by
    obtain ⟨J,r,off,lp,rp⟩ := MmsRotate.splitTwo (m := 3) w fd L l rfl
    have lb := subset_union_left.trans (r.trans inc)
    have jb := subset_union_right.trans (r.trans inc)
    have ly := lb.trans bs
    have jy := jb.trans bs
    have order : P W (J ∪ Z) [a,a,a,b,b,c] := rp.join z (sep.symm.mono_left jb)
    rw [union_comm (L.biUnion f) X]
    apply highSlice h n loc mn x lp (xy.mono_right ly) order
    · exact disjoint_union_left.mpr ⟨xy.mono_right (union_subset jy zs),
        disjoint_union_right.mpr ⟨off,sep.symm.mono_left lb⟩⟩
    exact (union_subset (union_subset_union (Subset.refl _) ly)
      ((union_subset jy zs).trans subset_union_right)).trans sub
  obtain ⟨L,_,l⟩ := exists_subset_card_eq
    (show 2 ≤ (univ : Finset (Fin 5)).card by simp)
  have few := gatherTwoSlots 1 (by decide : 2 ≤ 5) (C d) (univ.biUnion f ∪ X) X f
    (Subset.refl _) (side L l).1 (fun L l => (side L l).2)
  have size : 3 ≤ (univ \ touch (C d) (univ.biUnion f ∪ X)).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have three : P W (univ \ (univ.biUnion f ∪ X)) (List.replicate 3 d) := by
    apply reps.mpr
    apply pick (C d) size (h.hd d)
    · intro t _
      apply h.ok d t _ (Subset.refl _)
      have nw : ¬ R d t ∅ := by
        intro he
        exact (((h.rule d t).2 ∅).mp he) ((h.rule d t).1 _ _ (empty_subset _) he)
      apply ((h.rule d t).2 _).mpr
      simpa using nw
    exact fun t ht => subset_sdiff.mpr ⟨subset_univ _,not_not.mp (mt touched.mpr (mem_sdiff.mp ht).2)⟩
  have five : P W (univ.biUnion f) (List.replicate 5 a) := reps.mpr
    ⟨f,w,fun t => subset_biUnion_of_mem _ (mem_univ _),fd⟩
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles a d b c e := ⟨ad,ab,ac,ae,bd.symm,cd.symm,de,bc,be,ce⟩
  have pe : ([0,0,0,0,0,1,1,3,3,3] : List I).Perm [0,0,0,0,0,3,3,3,1,1] := by decide
  exact no532 h n' (((five.join x (xy.symm.mono_left (inc.trans bs))).join three disjoint_sdiff).shuffle
    (pe.map ![a,b,c,d,e]))
end
end MmsSpares

open MmsNext MmsGuard MmsCube MmsSpares MmsNarrow

theorem mms_five_four_one_rainbow {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (loc : ∀ i X, W i X → ∃ j, X ⊆ C i j ∧ R i j X)
    (G : Finset α) (a b c d e : Fin 5)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (p : mms_pack_slots W ∅ G ([a,a,a,a,a,b,b,b,b,c].map fun x => (x,false)) ∨
      mms_pack_slots W ∅ G ([a,a,a,a,b,b,b,c,c].map fun x => (x,false)) ∨
      mms_pack_slots W ∅ G ([a,a,a,b,b,c,c,d].map fun x => (x,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)) := by
  by_contra no
  have h : Counter W C R := ⟨hd,hr,ok,no⟩
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  rcases p with p|p|p
  · exact noHigh h loc G ⟨a,b,c,d,e,n,p⟩
  · obtain ⟨H,_,q⟩ := down432 h n p
    exact noHigh h loc H q
  exact noHigh h loc G (from3221 h n p)
