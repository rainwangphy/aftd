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

/-!
# mms_dense_minimum_five_four

Topic: fair_division   Node: e228f8c47426

Provenance: helper lemma. OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/density.md and full_grid.md, experiments 83569, 83623 and 83626. Builds on the structural pair argument and subadditive_half_mms_five_pair.

On a finite set each of five rows has five internally disjoint classes, each equipped with a monotone self-dual rule. All accepted subsets of classes must win for their rows, and other wins are allowed. Let a,b,c,d,e be distinct. A pool G contains two disjoint regions X,Y with disjoint wins a,a,a,b,b on X and a,a,b,b on Y. Let S be a c win in X confined to a class of c. Then there is a rainbow, a packing of counts 4,2,2 or 3,3,2 on some three distinct rows, a packing with five wins for one of d,e and four for the other on a proper subset of G, or S meets every class of both a and b.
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


def EightTriple (W : I → Finset α → Prop) :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    (P W univ [i,i,i,i,j,j,k,k] ∨ P W univ [i,i,i,j,j,j,k,k])

theorem twoInFour (h : Counter W C R) (no : ¬ EightTriple W)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : P W X [a,a,b,b]) : P W X [c,c] := by
  have bad : ¬ P W (univ \ X) (List.replicate 4 c) :=
    fun w => no ⟨c,a,b,ac.symm,bc.symm,ab,.inl ((w.join p sdiff_disjoint).up (subset_univ _))⟩
  obtain ⟨_,_,_,w⟩ := hits (m := 2) h c X rfl bad
  exact w.up inter_subset_right

theorem no55 (h : Counter W C R) (no : ¬ EightTriple W)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : Ten W a b) : False := by
  have perm : ([0,0,0,0,0,1,1,1,1,1] : List I).Perm [0,0,0,1,1,1,0,0,1,1] := by decide
  have raw : P W univ ([a,a,a,b,b,b] ++ [a,a,b,b]) := P.shuffle p (perm.map ![a,b,c,a,b])
  obtain ⟨T,U,_,tu,t,u⟩ := raw.pieces
  exact no ⟨a,b,c,ab,ac,bc,.inr ((t.join (twoInFour h no ab ac bc u) tu).up (subset_univ _))⟩

theorem squareSingleton (h : Counter W C R) (no : ¬ EightTriple W)
    (n : Roles a b c d e) (p : Square W d e X) (cx : W c S)
    (off : Disjoint X S) (i : I) : ¬ Disjoint S (C a i) := by
  intro away
  have perm : ([3,3,3,3,4,4,4,4] : List I).Perm [3,3,4,4,3,3,4,4] := by decide
  have raw : P W X ([d,d,e,e] ++ [d,d,e,e]) := P.shuffle p (perm.map ![a,b,c,d,e])
  obtain ⟨T,U,sub,tu,t,u⟩ := raw.pieces
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have two := twoInFour h no de bd.symm be.symm u
  have sw : ([3,3,4,4,1,1] : List I).Perm [3,4,1,3,4,1] := by decide
  have r : P W X ([d,e,b] ++ [d,e,b]) :=
    ((t.join two tu).up sub).shuffle (sw.map ![a,b,c,d,e])
  have n' : Roles d e b c a :=
    ⟨de,bd.symm,cd.symm,ad.symm,be.symm,ce.symm,ae.symm,bc,ab.symm,ac.symm⟩
  obtain ⟨V,L,vl,sep,v,l⟩ := r.pieces
  have win (Y : Finset α) (yx : Y ⊆ X) (q : P W Y [d,e,b]) : R a i Y :=
    h.cover n' q cx (off.mono_left yx) (Subset.refl _)
      (fun _ hz ha => (disjoint_left.mp away hz ha).elim)
  exact MmsOrientation.intersect (h.rule a i)
    (win V (subset_union_left.trans vl) v) (win L (subset_union_right.trans vl) l)
    (fun _ _ hy hz => disjoint_left.mp sep hy hz)

theorem meetSpare (h : Counter W C R) (no : ¬ EightTriple W)
    (n : Roles a b c d e) (mn : ∀ H ⊂ G, ¬ Nine W d e H)
    (r : P W X [a,a,b,b,c,c]) (cx : W c S)
    (off : Disjoint X S) (sub : X ∪ S ⊆ G) :
    (∀ i, ¬ Disjoint S (C a i)) ∧ (∀ i, ¬ Disjoint S (C b i)) := by
  have old := n
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := old
  have n' : Roles b a c d e := ⟨ab.symm,bc,bd,be,ac,ad,ae,cd,ce,de⟩
  by_cases sp : Spare W d e S
  · have perm : ([0,0,1,1,2,2] : List I).Perm [0,1,2,0,1,2] := by decide
    have raw : P W X ([a,b,c] ++ [a,b,c]) := r.shuffle (perm.map ![a,b,c,d,e])
    obtain ⟨T,U,tu,sep,t,u⟩ := raw.pieces
    have st := off.symm.mono_right (subset_union_left.trans tu)
    have su := off.symm.mono_right (subset_union_right.trans tu)
    rcases squeeze h n t u sp sep st su ((union_subset_union tu (Subset.refl _)).trans sub)
        with ten|⟨H,hs,w⟩
    · exact (no55 h no de ad.symm ae.symm ten).elim
    exact (mn H hs w).elim
  unfold Spare at sp
  push Not at sp
  obtain ⟨T,ts,t⟩ := sp
  exact ⟨squareSingleton (X := T) h no n t cx ts.symm,
    squareSingleton (X := T) h no n' t cx ts.symm⟩


theorem dense32 (h : Counter W C R) (no : ¬ EightTriple W)
    (n : Roles a b c d e) (mn : ∀ H ⊂ G, ¬ Nine W d e H)
    (x : P W X [a,a,a,b,b]) (y : P W Y [a,a,b,b]) (xy : Disjoint X Y) (sub : X ∪ Y ⊆ G)
    (sx : S ⊆ X) (si : S ⊆ C c i) (cs : W c S) :
    (∀ j, ¬ Disjoint S (C a j)) ∧ (∀ j, ¬ Disjoint S (C b j)) := by
  have bad : ¬ P W (univ \ X) (List.replicate 3 c) := by
    intro p
    have perm : ([2,2,2,0,0,0,1,1] : List I).Perm [0,0,0,2,2,2,1,1] := by decide
    obtain ⟨ab,ac,_,_,bc,_,_,_,_,_⟩ := n
    exact no ⟨a,c,b,ac,ab,bc.symm,.inr
      (((p.join x sdiff_disjoint).shuffle (perm.map ![a,b,c,d,e])).up (subset_univ _))⟩
  obtain ⟨L,len,win,_⟩ := hits (m := 3) h c X rfl bad
  have num : 2 ≤ (L.erase i).card := by rw [card_erase_eq_ite]; split <;> omega
  have two : P W (X \ C c i) [c,c] := by
    apply (reps (n := 2)).mpr
    apply pick (fun j => C c j ∩ X) num
      (fun _ _ ne => Disjoint.mono inter_subset_left inter_subset_left (h.hd c ne))
      (fun j hj => h.loc (win j (mem_erase.mp hj).2))
    exact fun _ hj => subset_sdiff.mpr ⟨inter_subset_right,
      Disjoint.mono_left inter_subset_left (h.hd c (mem_erase.mp hj).1)⟩
  have p := y.join two (xy.symm.mono_right sdiff_subset)
  apply meetSpare h no n mn p cs
  · exact disjoint_union_left.mpr ⟨xy.symm.mono_right sx,sdiff_disjoint.mono_right si⟩
  exact union_subset (union_subset (subset_union_right.trans sub)
    (sdiff_subset.trans (subset_union_left.trans sub))) (sx.trans (subset_union_left.trans sub))
end
end MmsSpares

open MmsNext MmsGuard MmsCube MmsSpares

theorem mms_dense_minimum_five_four {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (G : Finset α) (a b c d e : Fin 5)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (X Y : Finset α) (xy : Disjoint X Y) (sub : X ∪ Y ⊆ G)
    (x : mms_pack_slots W ∅ X ([a,a,a,b,b].map fun t => (t,false)))
    (y : mms_pack_slots W ∅ Y ([a,a,b,b].map fun t => (t,false)))
    (i : Fin 5) (S : Finset α) (sx : S ⊆ X) (si : S ⊆ C c i) (cs : W c S) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun t => (t,false)) ∨
    (∃ u v w : Fin 5, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (mms_pack_slots W ∅ Finset.univ ([u,u,u,u,v,v,w,w].map fun t => (t,false)) ∨
       mms_pack_slots W ∅ Finset.univ ([u,u,u,v,v,v,w,w].map fun t => (t,false)))) ∨
    (∃ H ⊂ G, mms_pack_slots W ∅ H ([d,d,d,d,d,e,e,e,e].map fun t => (t,false)) ∨
      mms_pack_slots W ∅ H ([e,e,e,e,e,d,d,d,d].map fun t => (t,false))) ∨
    ((∀ j, ¬ Disjoint S (C a j)) ∧ (∀ j, ¬ Disjoint S (C b j))) := by
  by_cases w : P W Finset.univ [0,1,2,3,4]
  · exact .inl w
  have h : Counter W C R := ⟨hd,hr,ok,w⟩
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  by_cases eight : EightTriple W
  · exact .inr (.inl eight)
  by_cases q : ∃ H ⊂ G, Nine W d e H
  · exact .inr (.inr (.inl q))
  push Not at q
  exact .inr (.inr (.inr (dense32 h eight n q x y xy sub sx si cs)))
