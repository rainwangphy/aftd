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

/-!
# mms_full_grid_all_pairs

Topic: fair_division   Node: 30c66a6c04a8

Provenance: helper lemma. OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/two_grids.md. Combines the pair descent in mms_disjoint_pairs_five_four with the new local square and the directed 422 proof. The strong edge proof adapts mms_four_two_two_strict_exchange. Compare the AFTD four-candidate result 2026-12-23-op-4106-12 and the previous grid and disjoint-pair tests.

On a finite ground set each of five rows has five internally disjoint classes with monotone self-dual rules. A set wins for a row if at least one rule of that row accepts it. Either one can pack disjoint wins on all five rows, or every ordered pair of distinct rows has all 25 class intersections nonempty and admits nine disjoint wins, five on the first and four on the second.
-/

namespace MmsSpares
open MmsCube
open Finset MmsNext MmsGuard MmsDouble
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {R : I → I → Finset α → Prop}
    {a b c d e : I} {G : Finset α} [Fintype α]
open MmsNarrow

theorem noFourth (h : Counter W C R) (n : Roles a b c d e) (bad : ¬ Joint W C d e)
    (p : P W G [a,a,a,a,b,b,c,c]) : False := by
  exact bad ⟨fun i j hole => gap422 h n ⟨i,j,hole⟩ p,
    pair422 h n p,pair422 h (turnRoles n) p⟩

theorem thinFromDefect (h : Counter W C R) (n : Roles a b c d e) (bad : ¬ Joint W C d e) :
    ThinSide W b a c := by
  have part (x y : I) (G : Finset α) (p : P W G [x,x,x,x,y,y,y,b,b])
      (r : Roles x y b d e) : False := by
    have perm : ([0,0,0,0,1,1,1,2,2] : List I).Perm [0,0,0,0,1,1,2,2,1] := by decide
    have q : P W G ([x,x,x,x,y,y,b,b] ++ [y]) := p.shuffle (perm.map ![x,y,b,d,e])
    obtain ⟨_,_,_,_,s,_⟩ := q.pieces
    exact noFourth h r bad s
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  exact ⟨fun G p => part a c G p ⟨ac,ab,ad,ae,bc.symm,cd,ce,bd,be,de⟩,
    fun G p => part c a G p ⟨ac.symm,bc.symm,cd,ce,ab,ad,ae,bd,be,de⟩⟩

def OutsideNine (W : I → Finset α → Prop) (d e : I) (G : Finset α) :=
  ∃ a b c, Roles a b c d e ∧ P W G [a,a,a,a,a,b,b,b,b]

theorem forceJoint (h : Counter W C R) (n : Roles a b c d e)
    (support : ∀ i S, W i S → ∃ j, R i j S) (p : Square W a b G) :
    Joint W C d e := by
  by_contra bad
  have first : OutsideNine W d e univ := ⟨a,b,c,n,((twoJoint h n p).resolve_right bad).2.1⟩
  obtain ⟨M,mg,lo⟩ := exists_min_image
    ((univ : Finset (Finset α)).filter (OutsideNine W d e)) Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,first⟩⟩
  obtain ⟨i,j,k,r,v⟩ := (mem_filter.mp mg).2
  have raw : P W M ([i] ++ [i,i,i,i,j,j,j,j]) := v
  obtain ⟨S,T,sub,st,s,t⟩ := raw.pieces
  obtain ⟨H,ht,q,strict⟩ := reduceJoint h r bad t
  have hm : H ∪ S ⊆ M :=
    (union_subset (ht.trans subset_union_right) subset_union_left).trans sub
  have off := st.symm.mono_left ht
  have active : ∃ l, R i l S := by
    obtain ⟨A,ha,w,_⟩ := (show mms_pack_slots W ∅ S [(i,false)] from s)
    obtain ⟨l,win⟩ := support _ _ w
    exact ⟨l,(h.rule _ _).1 _ _ ha win⟩
  obtain ⟨l,win⟩ := active
  have z := lift441 (thinFromDefect h r bad) h r q s win off
  have smaller : OutsideNine W d e (H ∪ S) := by
    obtain ⟨ij,ik,id,ie,jk,jd,je,kd,ke,de⟩ := r
    exact ⟨i,k,j,⟨ik,ij,id,ie,jk.symm,kd,ke,jd,je,de⟩,z⟩
  have inc := (eq_of_subset_of_card_le hm (lo _ (mem_filter.mpr ⟨mem_univ _,smaller⟩))).symm.subset
  exact strict fun _ x => (mem_union.mp (inc (sub (mem_union_right _ x)))).resolve_right
    (disjoint_left.mp st.symm x)

def Accepts (R : I → I → Finset α → Prop) (i : I) (S : Finset α) := ∃ j, R i j S

theorem get222 (h : Counter (Accepts R) C R) (n : Roles a b c d e) :
    P (Accepts R) univ [a,a,b,b,c,c] := by
  have cut : mms_cut_blocks (Accepts R) C := by
    intro i
    refine ⟨h.hd i,fun j S => ?_⟩
    by_cases r : R i j S
    · exact .inl (h.loc r)
    exact .inr ⟨j,not_not.mp (mt ((h.rule i j).2 _).mpr r)⟩
  let u : Fin 3 → I := ![a,b,c]
  have good : ¬ Stop (Accepts R ∘ u) 2 := by
    intro bad
    have c3 : mms_cut_blocks (Accepts R ∘ u) (C ∘ u) := fun i => cut (u i)
    obtain ⟨X,x,v,f,Y,y,w,g,z⟩ := mms_five_double_pivot cut a c d e
    obtain ⟨Z,zy,l,r⟩ := (show ∃ Z ⊆ Y, ∃ l, R b l Z from
      mms_three_quota_rigidity (k := 2) (by decide) c3 bad 0 1 Y w)
    have q : P (Accepts R) univ [a,b,c,d,e] :=
      ⟨X,x,v,f,Y,y,⟨l,(h.rule b l).1 _ _ zy r⟩,g,z⟩
    obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
    exact h.miss (q.shuffle (pairwiseOrder ab ac ad ae bc bd be cd ce de))
  let T : Fin (3*2) → Fin 3 := ![0,0,1,1,2,2]
  have count : ∀ j, (List.ofFn T).count j = 2 := by unfold T; decide
  have v := MmsDouble.slots count good
  change mms_pack_slots (Accepts R ∘ u) ∅ univ
    [(0,false),(0,false),(1,false),(1,false),(2,false),(2,false)] at v
  simp only [P,List.map_cons,List.map_nil,mms_pack_slots] at v ⊢
  exact v

theorem allPairs (h : Counter (Accepts R) C R) (de : d ≠ e) :
    Joint (Accepts R) C d e := by
  obtain ⟨a,b,c,n⟩ := selectThree d e de
  exact forceJoint h n (fun _ _ w => w)
    (squareOf222 h (switchRows n) (get222 h (switchRows n)))
end
end MmsSpares

open MmsNext MmsGuard MmsCube MmsSpares

theorem mms_full_grid_all_pairs {α : Type} [DecidableEq α] [Fintype α]
    {C : Fin 5 → Fin 5 → Finset α} {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j)) :
    let W := fun i S => ∃ j, R i j S
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun t => (t,false)) ∨
    ∀ d e, d ≠ e →
      (∀ k l, ¬ Disjoint (C d k) (C e l)) ∧
      mms_pack_slots W ∅ Finset.univ ([d,d,d,d,d,e,e,e,e].map fun t => (t,false)) := by
  intro W
  apply or_iff_not_imp_left.mpr
  intro no d e de
  have h : Counter (Accepts R) C R := ⟨hd,hr,fun _ j _ _ r => ⟨j,r⟩,no⟩
  have q := allPairs h de
  exact ⟨q.1,q.2.1⟩
