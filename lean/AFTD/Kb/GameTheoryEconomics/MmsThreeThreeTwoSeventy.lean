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
import AFTD.Kb.GameTheoryEconomics.MmsCompleteGridOrRainbow
import AFTD.Kb.GameTheoryEconomics.MmsThreeThreeTwoAllTriples
import AFTD.Kb.GameTheoryEconomics.MmsDenseGridOfFiveFour

/-!
# mms_three_three_two_seventy

Topic: fair_division   Node: 4abad603b063

Provenance: helper lemma. OP-4106, IN-3060. Toward subadditive_half_mms_five. Compare arXiv:2502.05141, arXiv:2612.31277 §4, the 34-good result 2026-12-27-op-4106-2, subadditive_half_mms_five_41 and subadditive_half_mms_five_eight_on_three. See state/campaigns/subadditive_half_mms_five/cycle332.md.

Five rows have five disjoint classes apiece with monotone self-dual rules on a finite set. Each accepted subset of a class is a win. If a region supports three disjoint wins each for two rows and two for a third distinct row, all eight disjoint, then either all five rows have simultaneous disjoint wins on the ground set or the region contains at least 70 goods.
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

def Overlap (C : I → I → Finset α) (d e : I) (X : Finset α) :=
  ∀ i l : I, 3 ≤ (univ.filter fun j => (∃ z ∈ X, z ∈ C d i ∧ z ∈ C e j) ∧
    (∃ z ∈ X, z ∈ C d l ∧ z ∈ C e j)).card

theorem commonMoves (h : Counter W C R) (n : Roles a b c d e)
    (q : P W U [a,b,c]) (x : P W X [a,b])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (ar : Edge C R d e T U) (silent : ∀ i, ¬ R d i U) : Overlap C d e X := by
  intro i l
  let cell (r j : I) := ∃ z ∈ X, z ∈ C d r ∧ z ∈ C e j
  let good (j : I) := cell i j ∧ cell l j
  change 3 ≤ (univ.filter good).card
  by_contra small
  have big : 3 ≤ (univ.filter fun j => ¬ good j).card := by
    have split := card_filter_add_card_filter_not (s := univ) good
    have total : (univ : Finset I).card = 5 := by decide
    omega
  obtain ⟨L,ls,lc⟩ := exists_subset_card_eq big
  obtain ⟨j,_,jl⟩ := exists_mem_notMem_of_card_lt_card
    (show L.card < (univ : Finset I).card by simp [lc,I])
  let B := C d i ∪ C d l
  have hit (r k : I) (rb : C d r ⊆ B) (bad : ¬ cell r k) :
      R e k (U ∪ (B \ X)) := by
    have miss : ¬ Arrow C R d e U X r k := by
      intro a'
      apply silent r
      apply (h.rule d r).1 _ _ _ ((mms_self_dual_local (h.rule d r) _).mpr a')
      intro z hz
      obtain ⟨zd,v⟩ := mem_inter.mp hz
      exact (mem_union.mp v).resolve_right (fun t =>
        bad ⟨z,(mem_inter.mp t).1,zd,(mem_inter.mp t).2⟩)
    exact (h.rule e k).1 _ _ (union_subset_union (Subset.refl _)
      (sdiff_subset_sdiff rb (Subset.refl _))) (initial h n q r k miss)
  have ew (k : I) (hk : k ∈ L) : R e k (U ∪ (B \ X)) := by
    by_cases z : cell i k
    · exact hit l k subset_union_right (fun u => (mem_filter.mp (ls hk)).2 ⟨z,u⟩)
    exact hit i k subset_union_left z
  have ep : P W ((U ∪ (B \ X)) \ C e j) [e,e,e] := by
    apply (reps (n := 3)).mpr
    apply pick (fun k => C e k ∩ (U ∪ (B \ X))) lc.ge
      (fun _ _ z => Disjoint.mono inter_subset_left inter_subset_left (h.hd e z))
      (fun k hk => h.loc (ew k hk))
    exact fun k hk => subset_sdiff.mpr ⟨inter_subset_right,
      (h.hd e (show k ≠ j from fun eq => jl (eq ▸ hk))).mono_left inter_subset_left⟩
  have dp : P W ((T ∪ (U ∩ C e j)) \ B) [d,d,d] := by
    apply (reps (n := 3)).mpr
    have size := (show ∀ r s : I, 3 ≤ ((univ.erase r).erase s).card by decide) i l
    apply pick (fun k => C d k ∩ (T ∪ (U ∩ C e j))) size
      (fun _ _ z => Disjoint.mono inter_subset_left inter_subset_left (h.hd d z))
      (fun k _ => h.loc (ar.1 k j))
    intro k hk
    obtain ⟨kl,hk⟩ := mem_erase.mp hk
    exact subset_sdiff.mpr ⟨inter_subset_right,(disjoint_union_right.mpr
      ⟨h.hd d (mem_erase.mp hk).1,h.hd d kl⟩).mono_left inter_subset_left⟩
  have off : Disjoint ((T ∪ (U ∩ C e j)) \ B) ((U ∪ (B \ X)) \ C e j) := by
    apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨uz,nd⟩ := mem_sdiff.mp hz
    obtain ⟨vz,ne⟩ := mem_sdiff.mp hy
    exact disjoint_left.mp tu
      ((mem_union.mp uz).resolve_right (fun g => ne (mem_inter.mp g).2))
      ((mem_union.mp vz).resolve_right (fun g => nd (mem_sdiff.mp g).1))
  have sep : Disjoint X (((T ∪ (U ∩ C e j)) \ B) ∪ ((U ∪ (B \ X)) \ C e j)) :=
    disjoint_union_right.mpr
      ⟨(disjoint_union_right.mpr ⟨xt,xu.mono_right inter_subset_left⟩).mono_right sdiff_subset,
        (disjoint_union_right.mpr ⟨xu,disjoint_sdiff⟩).mono_right sdiff_subset⟩
  obtain ⟨ab,_,ad,ae,_,bd,be,_,_,de⟩ := n
  exact h.miss (mms_three_three_one_one_rainbow h.hd h.rule h.ok _ d e a b de ad.symm
    bd.symm ae.symm be.symm ab ((dp.join ep off).join x sep.symm))

theorem twenty (h : Counter W C R) (x : Overlap C d e X) (y : Overlap C e d X) :
    20 ≤ X.card := by
  let L (a b i l : I) := univ.filter fun j =>
    (∃ z ∈ X, z ∈ C a i ∧ z ∈ C b j) ∧ (∃ z ∈ X, z ∈ C a l ∧ z ∈ C b j)
  have line (a b i : I) : (L a b i i).card ≤ (X ∩ C a i).card := by
    have cells (j) (hj : j ∈ L a b i i) : 1 ≤ ((X ∩ C a i) ∩ C b j).card := by
      obtain ⟨z,zx,zi,zj⟩ := (mem_filter.mp hj).2.1
      exact card_pos.mpr ⟨z,mem_inter.mpr ⟨mem_inter.mpr ⟨zx,zi⟩,zj⟩⟩
    simpa only [Nat.mul_one] using countDisjoint (h.hd b) _ cells
  by_cases big : ∀ i, 4 ≤ (L d e i i).card
  · have rows (i) (_ : i ∈ (univ : Finset I)) : 4 ≤ (X ∩ C d i).card :=
      (big i).trans (line d e i)
    simpa [I] using countDisjoint (h.hd d) _ rows
  push Not at big
  obtain ⟨i,small⟩ := big
  let J := L d e i i
  have three : J.card = 3 := le_antisymm (Nat.le_of_lt_succ small) (x i i)
  have same (l : I) : L d e i l = J := by
    apply eq_of_subset_of_card_le
    · intro j hj
      have m := (mem_filter.mp hj).2.1
      exact mem_filter.mpr ⟨mem_univ _,m,m⟩
    rw [three]
    exact x i l
  let M := X ∩ J.biUnion (C e)
  have dense (j) (hj : j ∈ J) : 5 ≤ (M ∩ C e j).card := by
    have cells (l) (_ : l ∈ (univ : Finset I)) : 1 ≤ ((M ∩ C e j) ∩ C d l).card := by
      have jl : j ∈ L d e i l := by rw [same l]; exact hj
      obtain ⟨z,zx,zl,zj⟩ := (mem_filter.mp jl).2.2
      have zm : z ∈ M := mem_inter.mpr ⟨zx,mem_biUnion.mpr ⟨j,hj,zj⟩⟩
      exact card_pos.mpr ⟨z,mem_inter.mpr ⟨mem_inter.mpr ⟨zm,zj⟩,zl⟩⟩
    simpa [I] using countDisjoint (h.hd d) _ cells
  have first : 15 ≤ M.card := by
    simpa [three] using countDisjoint (h.hd e) _ dense
  have sparse (j) (hj : j ∈ univ \ J) : 3 ≤ ((X \ M) ∩ C e j).card := by
    have bound : 3 ≤ (L e d j j).card := y j j
    apply (bound.trans (line e d j)).trans
    apply card_le_card
    intro z hz
    obtain ⟨zx,zj⟩ := mem_inter.mp hz
    refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨zx,?_⟩,zj⟩
    intro zm
    obtain ⟨k,hk,zk⟩ := mem_biUnion.mp (mem_inter.mp zm).2
    have ne : j ≠ k := fun eq => (mem_sdiff.mp hj).2 (eq.symm ▸ hk)
    exact disjoint_left.mp (h.hd e ne) zj zk
  have rest := countDisjoint (h.hd e) _ sparse
  have mx : M ⊆ X := inter_subset_left
  rw [card_sdiff_of_subset (subset_univ J),three,card_sdiff_of_subset mx] at rest
  have five : (univ : Finset I).card = 5 := by simp [I]
  omega

theorem quietSource (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (x : P W X [a,b])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (ar : Edge C R d e T U) (i : I) : ¬ R d i T := by
  intro pos
  have rev := allArrows (i := 0) (j := i) h (turnRoles n) q p x tu.symm xu xt
    (fun k _ => h.cover n q (h.loc pos) (tu.symm.mono_right inter_subset_right)
      subset_union_left (fun _ hz _ => mem_union_right _ (mem_inter.mpr (mem_inter.mp hz).symm)))
  have sq := splice h tu ar ⟨rev.2,rev.1⟩
  exact mixed h n x _ (disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨xt,xu⟩,xt⟩) sq

theorem overlapPair (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (x : P W X [a,b])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (ar : Edge C R d e T U) : Overlap C d e X ∧ Overlap C e d X := by
  have raw : P W T ([a,b] ++ [c]) := p
  obtain ⟨Y,S,ys,sep,y,s⟩ := raw.pieces
  have yt := subset_union_left.trans ys
  have st := subset_union_right.trans ys
  have r := x.join s (xt.mono_right st)
  have uv := disjoint_union_right.mpr ⟨xu.symm,tu.symm.mono_right st⟩
  have yu := tu.mono_left yt
  have yv := disjoint_union_right.mpr ⟨xt.symm.mono_left yt,sep⟩
  have nextEdge := turnThird h n q r x y tu xt xu uv yu yv subset_union_left ar
  exact ⟨commonMoves h n q x tu xt xu ar (quietSource h n q r y uv yu yv nextEdge),
    commonMoves h (turnRoles n) q x tu xt xu ⟨ar.2,ar.1⟩
      (quietSource h (turnRoles n) q r y uv yu yv ⟨nextEdge.2,nextEdge.1⟩)⟩

theorem oneTripleSize (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (x : P W X [a,b])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U) : 25 ≤ T.card := by
  have perm : ([0,1,2,0,1] : List I).Perm [0,0,1,1,2] := by decide
  have w : P W (U ∪ X) [a,a,b,b,c] := (q.join x xu.symm).shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  exact countGrid (a := d) (b := e) h ((mms_three_three_two_all_triples h.hd h.rule h.ok
    a b c d e ab ac ad ae bc bd be cd ce de T (U ∪ X)
    (disjoint_union_right.mpr ⟨tu,xt.symm⟩) p w).resolve_left h.miss)

theorem sizeOfShape (h : Counter W C R) (n : Roles a b c d e)
    (p : P W G [a,a,a,b,b,b,c,c]) : 70 ≤ G.card := by
  have perm : ([0,0,0,1,1,1,2,2] : List I).Perm [0,1,2,0,1,2,0,1] := by decide
  have raw : P W G ([a,b,c] ++ ([a,b,c] ++ [a,b])) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,M,sub,tm,t,m⟩ := raw.pieces
  obtain ⟨U,X,ux,off,u,x⟩ := m.pieces
  have tu := tm.mono_right (subset_union_left.trans ux)
  have xt := tm.symm.mono_left (subset_union_right.trans ux)
  have ht := oneTripleSize h n t u x tu xt off.symm
  have hu := oneTripleSize h n u t x tu.symm off.symm xt
  have both : Overlap C d e X ∧ Overlap C e d X := by
    rcases orient332 h n t u x tu xt off.symm with l|r
    · exact overlapPair h n t u x tu xt off.symm l
    exact overlapPair h n u t x tu.symm off.symm xt r
  have hx := twenty h both.1 both.2
  have t1 := card_le_card sub
  have t2 := card_le_card ux
  rw [card_union_of_disjoint tm] at t1
  rw [card_union_of_disjoint off] at t2
  omega

end
end MmsSpares

open MmsSpares MmsNext MmsGuard MmsCube Finset in
theorem mms_three_three_two_seventy {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (G : Finset α) (a b c : Fin 5) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : mms_pack_slots W ∅ G ([a,a,a,b,b,b,c,c].map fun t => (t,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun t => (t,false)) ∨
    70 ≤ G.card := by
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨d,e,n⟩ := extendTriple ab ac bc
  exact sizeOfShape ⟨hd,hr,ok,no⟩ n p
