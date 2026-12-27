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

/-!
# mms_restricted_spare_square

Topic: fair_division   Node: 23b9e235fa15

Provenance: helper lemma. OP-4106, IN-2979, campaign subadditive_half_mms_five. Compare arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/fixed_class.md, experiments 83687, 83689 and 83702.

On a finite set each of five rows has five internally disjoint classes, each equipped with a monotone self-dual rule. All accepted subsets of classes must win for their own rows. Fix distinct rows a,b,c,d,e and disjoint wins in counts 2,2,2 on a,b,c inside G. Then there is a rainbow, a packing of counts 4,2,2 or 3,3,2 on some three rows, or the following holds. One can order d,e as u,v and fix one class j of v. For every extra a win X disjoint from G there is a class i of u such that four wins each of u and v fit disjointly inside G together with the part of X in class i of u but outside class j of v.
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


theorem localSlice (h : Counter W C R) (n : Roles a b c d e)
    (u : P W U [a,b,c]) (tu : Disjoint T U) (xu : Disjoint X U)
    (col : ∀ l, l ≠ i → Arrow C R d e T U l j)
    (hit : R d i (T ∪ X)) (sub : T ∪ U ⊆ G) :
    Square W d e (G ∪ ((X ∩ C d i) \ C e j)) := by
  have w (k) : R e k (U ∪ ((T ∪ X) ∩ C d i)) :=
    h.cover n u (h.loc hit)
      ((disjoint_union_right.mpr ⟨tu.symm,xu.symm⟩).mono_right inter_subset_right)
      subset_union_left (fun _ hz _ => mem_union_right _ (mem_inter.mpr (mem_inter.mp hz).symm))
  have p := allBut (S := T ∪ (U ∩ C e j)) h i col
  have q := allBut h j (fun k _ => w k)
  have off : Disjoint ((T ∪ (U ∩ C e j)) \ C d i) ((U ∪ ((T ∪ X) ∩ C d i)) \ C e j) := by
    apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨uz,nd⟩ := mem_sdiff.mp hz
    obtain ⟨vz,ne⟩ := mem_sdiff.mp hy
    exact disjoint_left.mp tu
      ((mem_union.mp uz).resolve_right (fun g => ne (mem_inter.mp g).2))
      ((mem_union.mp vz).resolve_right (fun g => nd (mem_inter.mp g).2))
  apply (p.join q off).up
  apply union_subset (sdiff_subset.trans
    ((union_subset_union (Subset.refl _) inter_subset_left).trans (sub.trans subset_union_left)))
  intro z hz
  obtain ⟨m,ne⟩ := mem_sdiff.mp hz
  rcases mem_union.mp m with y|y
  · exact mem_union_left _ (sub (mem_union_right _ y))
  obtain ⟨v,di⟩ := mem_inter.mp y
  rcases mem_union.mp v with t|x
  · exact mem_union_left _ (sub (mem_union_left _ t))
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨x,di⟩,ne⟩)

theorem chooseSide (h : Counter W C R) (no : ¬ EightTriple W)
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
  exact no55 h no de ad.symm ae.symm ten

theorem fixedColumn (h : Counter W C R) (no : ¬ EightTriple W)
    (n : Roles a b c d e) (p : P W T [a,b,c]) (q : P W U [a,b,c])
    (sub : T ∪ U ⊆ G) (tu : Disjoint T U) (col : ∀ i, Arrow C R d e T U i j)
    (x : W a X) (xg : Disjoint X G) :
    ∃ i, Square W d e (G ∪ ((X ∩ C d i) \ C e j)) := by
  have low : Low W := by
    intro M hi
    apply endgame h _ hi
    rintro ⟨i,j,k,ij,ik,jk,r⟩
    exact no ⟨i,j,k,ij,ik,jk,.inr r⟩
  obtain ⟨i,w⟩ := oneHit low h (turnRoles n) p (one x)
    (xg.symm.mono_left (subset_union_left.trans sub))
  exact ⟨i,localSlice h n q tu (xg.mono_right (subset_union_right.trans sub)) (fun l _ => col l) w sub⟩
end
end MmsSpares

open MmsNext MmsGuard MmsCube MmsSpares

theorem mms_restricted_spare_square {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (G : Finset α) (a b c d e : Fin 5)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (p : mms_pack_slots W ∅ G ([a,a,b,b,c,c].map fun t => (t,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun t => (t,false)) ∨
    (∃ u v w : Fin 5, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (mms_pack_slots W ∅ Finset.univ ([u,u,u,u,v,v,w,w].map fun t => (t,false)) ∨
       mms_pack_slots W ∅ Finset.univ ([u,u,u,v,v,v,w,w].map fun t => (t,false)))) ∨
    ∃ u v j : Fin 5, ((u = d ∧ v = e) ∨ (u = e ∧ v = d)) ∧
      ∀ X : Finset α, W a X → Disjoint X G → ∃ i,
        mms_pack_slots W ∅ (G ∪ ((X ∩ C u i) \ C v j)) ([u,u,u,u,v,v,v,v].map fun t => (t,false)) := by
  by_cases w : P W Finset.univ [0,1,2,3,4]
  · exact .inl w
  have h : Counter W C R := ⟨hd,hr,ok,w⟩
  by_cases eight : EightTriple W
  · exact .inr (.inl eight)
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  have perm : ([0,0,1,1,2,2] : List I).Perm [0,1,2,0,1,2] := by decide
  have raw : P W G ([a,b,c] ++ [a,b,c]) := P.shuffle p (perm.map ![a,b,c,d,e])
  obtain ⟨T,U,sub,tu,t,u⟩ := raw.pieces
  right
  right
  rcases chooseSide h eight n t u sub tu with sq|⟨j,col⟩|⟨j,col⟩
  · exact ⟨d,e,0,.inl ⟨rfl,rfl⟩,fun X _ _ => ⟨0,P.up sq Finset.subset_union_left⟩⟩
  · exact ⟨d,e,j,.inl ⟨rfl,rfl⟩,fun _ => fixedColumn h eight n t u sub tu col⟩
  rw [Finset.union_comm] at sub
  exact ⟨e,d,j,.inr ⟨rfl,rfl⟩,fun _ => fixedColumn h eight (turnRoles n) u t sub tu.symm col⟩
