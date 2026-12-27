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

/-!
# mms_forced_grid_and_nine

Topic: fair_division   Node: fd59216a0535

Provenance: helper lemma. OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/two_grids.md. Combines the pair descent in mms_disjoint_pairs_five_four with the new local square and the directed 422 proof. The strong edge proof adapts mms_four_two_two_strict_exchange. Compare the AFTD four-candidate result 2026-12-23-op-4106-12 and the previous grid and disjoint-pair tests.

On a finite set each of five rows has five internally disjoint classes, each with a monotone self-dual rule. Each accepted subset of a class wins for its row, and other wins are allowed. Fix five distinct rows a,b,c,d,e. If four wins each on a and b fit disjointly then either all five rows have disjoint wins, or one of the pairs a,b and d,e satisfies all three properties. Its classes intersect in all 25 pairs, and there are packings giving five wins to one row and four to the other in both orders separately.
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

def Hole (C : I → I → Finset α) (a b : I) := ∃ i j, Disjoint (C a i) (C b j)

theorem demandTwo (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (gap : Disjoint (C d i) (C e j)) :
    R d i T ∨ R e j T := by
  by_cases q : R d i T
  · exact .inl q
  have v : R d i (C d i \ T) := not_not.mp (mt ((h.rule d i).2 _).mpr q)
  exact .inr (h.cover n p (h.ok d i _ sdiff_subset v) disjoint_sdiff (Subset.refl _)
    (fun _ hz he => (disjoint_left.mp gap (mem_sdiff.mp hz).1 he).elim))

theorem dualColumn (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (tu : Disjoint T U)
    (x : R d i T) (y : R e j U) : Square W d e (T ∪ U) := by
  have col (k) : Arrow C R d e T U k j := h.cover (turnRoles n) p (h.loc y)
    (tu.mono_right inter_subset_right) subset_union_left
      (fun _ hz _ => mem_union_right _ (mem_inter.mpr (mem_inter.mp hz).symm))
  have s := localSlice (X := T) (i := i) (j := j) h n q tu tu (fun k _ => col k)
    ((h.rule d i).1 _ _ subset_union_left x) (Subset.refl _)
  exact P.up s (union_subset (Subset.refl _) (sdiff_subset.trans
    (inter_subset_left.trans subset_union_left)))

theorem gap222 (h : Counter W C R) (n : Roles a b c d e)
    (bad : Hole C d e) (p : P W G [a,a,b,b,c,c]) : Square W d e G := by
  have perm : ([0,0,1,1,2,2] : List I).Perm [0,1,2,0,1,2] := by decide
  have raw : P W G ([a,b,c] ++ [a,b,c]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,U,sub,tu,t,u⟩ := raw.pieces
  obtain ⟨i,j,gap⟩ := bad
  rcases demandTwo h n t gap with x|x <;> rcases demandTwo h n u gap with y|y
  · exact (MmsOrientation.intersect (h.rule d i) x y (fun _ _ z w => disjoint_left.mp tu z w)).elim
  · exact P.up (dualColumn h n t u tu x y) sub
  · rw [union_comm] at sub
    exact P.up (dualColumn h n u t tu.symm y x) sub
  exact (MmsOrientation.intersect (h.rule e j) x y (fun _ _ z w => disjoint_left.mp tu z w)).elim

theorem gap332 (h : Counter W C R) (n : Roles a b c d e)
    (bad : Hole C d e) (p : P W G [a,a,a,b,b,b,c,c]) : False := by
  have perm : ([0,0,0,1,1,1,2,2] : List I).Perm [0,0,1,1,2,2,0,1] := by decide
  have raw : P W G ([a,a,b,b,c,c] ++ [a,b]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,U,_,tu,t,u⟩ := raw.pieces
  exact mixed h n u _ tu.symm (gap222 h n bad t)

theorem gap422 (h : Counter W C R) (n : Roles a b c d e)
    (bad : Hole C d e) (p : P W G [a,a,a,a,b,b,c,c]) : False := by
  have perm : ([0,0,0,0,1,1,2,2] : List I).Perm [0,0,1,1,2,2,0,0] := by decide
  have raw : P W G ([a,a,b,b,c,c] ++ [a,a]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,U,_,tu,t,u⟩ := raw.pieces
  exact no442 h (rotatingRows n) (P.join (gap222 h n bad t) u tu)

theorem gapCut (h : Counter W C R) (n : Roles a b c d e) (bad : Hole C d e)
    (mn : ∀ H ⊆ G, Square W d e H → G ⊆ H)
    (x : P W X [a,a]) (y : P W Y [b,b]) (xy : Disjoint X Y)
    (s : P W S [a,a,b,b]) (off : Disjoint (X ∪ Y) S) (inc : (X ∪ Y) ∪ S ⊆ G) :
    1 ≤ (touch (C c) X).card ∧ (touch (C c) (X ∪ Y)).card ≤ 2 := by
  have no4 : ¬ P W (univ \ (X ∪ Y)) (List.replicate 4 c) := by
    intro w
    obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
    exact gap422 h ⟨ac.symm,bc.symm,cd,ce,ab,ad,ae,bd,be,de⟩ bad
      (w.join (x.join y xy) sdiff_disjoint)
  obtain ⟨L,size,win,r⟩ := hits (m := 2) h c _ rfl no4
  constructor
  · by_contra! few
    have low : touch (C c) X = ∅ := card_eq_zero.mp (by omega)
    have two : P W Y [c,c] := by
      apply P.up r
      intro z hz
      obtain ⟨zl,g⟩ := mem_inter.mp hz
      obtain ⟨i,_,zz⟩ := mem_biUnion.mp zl
      exact (mem_union.mp g).resolve_left fun xx =>
        notMem_empty i (low ▸ (touched.mpr (not_disjoint_iff.mpr ⟨z,zz,xx⟩)))
    have w := x.join two xy
    have perm : ([0,0,2,2,0,0,1,1] : List I).Perm [0,0,0,0,1,1,2,2] := by decide
    exact gap422 h n bad ((w.join s off).shuffle (perm.map ![a,b,c,d,e]))
  have weak : Disjoint (L.biUnion (C c) ∩ (X ∪ Y)) S := off.mono_left inter_subset_right
  have back := mn _ ((union_subset_union inter_subset_right (Subset.refl _)).trans inc)
    (gap222 h n bad ((s.join r weak.symm).up (by rw [union_comm])))
  have cov : X ∪ Y ⊆ L.biUnion (C c) := by
    intro z hz
    exact (mem_inter.mp ((mem_union.mp (back (inc (mem_union_left _ hz)))).resolve_right
      (disjoint_left.mp off hz))).1
  exact (card_le_card (thin (h.hd c) cov)).trans size.le


theorem gapReduce (h : Counter W C R) (n : Roles a b c d e)
    (bad : Hole C d e) (p : Square W a b G) :
    ∃ H ⊆ G, Square W d e H ∧ ¬ G ⊆ H := by
  by_contra! mn
  have raw : P W G ([a,a] ++ ([a,a] ++ List.replicate 4 b)) := p
  obtain ⟨X,Y,sub,xy,x,y⟩ := raw.pieces
  obtain ⟨Z,B,zb,sep,z,bp⟩ := y.pieces
  obtain ⟨f,w,s,fd⟩ := reps.mp bp
  have inc : univ.biUnion f ⊆ B := biUnion_subset.mpr fun t _ => s t
  have bs := subset_union_right.trans zb
  have zs := subset_union_left.trans zb
  have side (L : Finset (Fin 4)) (l : L.card = 2) :
      1 ≤ (touch (C c) X).card ∧ (touch (C c) (L.biUnion f ∪ X)).card ≤ 2 := by
    obtain ⟨J,r,off,lp,rp⟩ := MmsRotate.splitTwo (m := 2) w fd L l rfl
    have lb := subset_union_left.trans (r.trans inc)
    have jb := subset_union_right.trans (r.trans inc)
    have ly := lb.trans bs
    have jy := jb.trans bs
    have order : P W (Z ∪ J) [a,a,b,b] := z.join rp (sep.mono_right jb)
    rw [union_comm (L.biUnion f) X]
    apply gapCut h n bad mn x lp (xy.mono_right ly) order
    · exact disjoint_union_left.mpr ⟨xy.mono_right (union_subset zs jy),
        disjoint_union_right.mpr ⟨sep.symm.mono_left lb,off⟩⟩
    exact (union_subset (union_subset_union (Subset.refl _) ly)
      ((union_subset zs jy).trans subset_union_right)).trans sub
  obtain ⟨L,_,l⟩ := exists_subset_card_eq
    (show 2 ≤ (univ : Finset (Fin 4)).card by simp)
  have few := gatherTwoSlots 1 (by decide : 2 ≤ 4) (C c) (univ.biUnion f ∪ X) X f
    (Subset.refl _) (side L l).1 (fun L l => (side L l).2)
  have outside : P W (univ \ (univ.biUnion f ∪ X)) (List.replicate 3 c) := by
    by_contra nt
    obtain ⟨J,len,win,_⟩ := hits (m := 3) h c _ rfl nt
    have ct : J ⊆ touch (C c) (univ.biUnion f ∪ X) := by
      intro i hi
      apply touched.mpr
      intro di
      exact ((h.rule _ _).2 _ |>.mp (win i hi))
        ((h.rule c i).1 _ _ (subset_sdiff.mpr ⟨inter_subset_left,di.mono_left inter_subset_left⟩)
          ((mms_self_dual_local (h.rule c i) _).mpr (win i hi)))
    have count := (card_le_card ct).trans few
    omega
  have three : P W (univ.biUnion f) (List.replicate 3 b) :=
    reps.mpr (subfamily w fd (by simp))
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles c b a d e :=
    ⟨bc.symm,ac.symm,cd,ce,ab.symm,bd,be,ad,ae,de⟩
  exact gap332 h n' bad (outside.join (three.join x (xy.symm.mono_left (inc.trans bs)))
    sdiff_disjoint)


def Joint (W : I → Finset α → Prop) (C : I → I → Finset α) (a b : I) :=
  (∀ i j, ¬ Disjoint (C a i) (C b j)) ∧ Leads W a b ∧ Leads W b a

theorem switchRows (n : Roles a b c d e) : Roles d e c a b := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  exact ⟨de,cd.symm,ad.symm,bd.symm,ce.symm,ae.symm,be.symm,ac.symm,bc.symm,ab⟩

theorem reduceJoint (h : Counter W C R) (n : Roles a b c d e) (bad : ¬ Joint W C d e)
    (p : Square W a b G) : ∃ H ⊆ G, Square W d e H ∧ ¬ G ⊆ H := by
  by_cases hole : Hole C d e
  · exact gapReduce h n hole p
  by_cases first : Leads W d e
  · have other : ¬ Leads W e d :=
      fun second => bad ⟨fun i j miss => hole ⟨i,j,miss⟩,first,second⟩
    obtain ⟨H,s,r,x⟩ := reduce h (turnRoles n) other p
    exact ⟨H,s,reverseSquare r,x⟩
  exact reduce h n first p

theorem twoJoint (h : Counter W C R) (n : Roles a b c d e)
    (p : Square W a b G) : Joint W C a b ∨ Joint W C d e := by
  by_contra! no
  let test := fun S => Square W a b S ∨ Square W d e S
  obtain ⟨M,mg,lo⟩ := exists_min_image ((univ : Finset (Finset α)).filter test) Finset.card
    ⟨G,mem_filter.mpr ⟨mem_univ _,.inl p⟩⟩
  have mn : ∀ H ⊆ M, test H → M ⊆ H := fun H sub hh =>
    (eq_of_subset_of_card_le sub (lo H (mem_filter.mpr ⟨mem_univ _,hh⟩))).symm.subset
  rcases (mem_filter.mp mg).2 with u|u
  · obtain ⟨H,s,w,k⟩ := reduceJoint h n no.2 u
    exact k (mn H s (.inr w))
  obtain ⟨H,s,w,k⟩ := reduceJoint h (switchRows n) no.1 u
  exact k (mn H s (.inl w))
end
end MmsSpares

open MmsNext MmsGuard MmsCube MmsSpares

theorem mms_forced_grid_and_nine {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (G : Finset α) (a b c d e : Fin 5)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (p : mms_pack_slots W ∅ G ([a,a,a,a,b,b,b,b].map fun t => (t,false))) :
    let Q := fun i j : Fin 5 =>
      (∀ k l, ¬ Disjoint (C i k) (C j l)) ∧
      mms_pack_slots W ∅ Finset.univ ([i,i,i,i,i,j,j,j,j].map fun t => (t,false)) ∧
      mms_pack_slots W ∅ Finset.univ ([j,j,j,j,j,i,i,i,i].map fun t => (t,false))
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun t => (t,false)) ∨
      Q a b ∨ Q d e := by
  intro Q
  by_cases w : P W Finset.univ [0,1,2,3,4]
  · exact .inl w
  have h : Counter W C R := ⟨hd,hr,ok,w⟩
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  exact .inr (twoJoint (G := G) h n p)
