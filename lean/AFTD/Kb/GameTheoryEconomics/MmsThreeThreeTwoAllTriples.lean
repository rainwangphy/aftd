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
import AFTD.Kb.GameTheoryEconomics.MmsCompleteGridOrRainbow

/-!
# mms_three_three_two_all_triples

Topic: fair_division   Node: 9e98b5e1685f

Provenance: helper lemma. OP-4106, IN-3060. Step on the 332 alternative of mms_five_or_eight_on_three. See state/campaigns/subadditive_half_mms_five/cycle332.md. Compare arXiv:2502.05141 and arXiv:2612.31277 §4.

On a finite ground set five rows have five disjoint classes each, with monotone self-dual rules. Every accepted subset of a class wins for the row. One region G contains three disjoint wins on a,b,c and another disjoint region contains two a wins, two b wins and one c win, all disjoint. Either there are simultaneous disjoint wins for all five rows or G meets every intersection of a class of the fourth row with a class of the fifth.
-/

set_option maxHeartbeats 1500000
namespace MmsSpares
open MmsCube
open Finset MmsNext MmsGuard MmsDouble
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {R : I → I → Finset α → Prop}
    {a b c d e i j k : I} {T U V G S : Finset α}
variable {X Y Z : Finset α} [Fintype α]
open MmsNarrow

theorem threeAtColumn (F : I → I → Prop) (many : ∀ j k l, ∃ i, i ≠ k ∧ i ≠ l ∧ F j i) :
    ∃ i, 3 ≤ (univ.filter fun k => F k i).card := by
  classical
  have three (j : I) : 3 ≤ (univ.filter (F j)).card := by
    obtain ⟨k,_,_,a⟩ := many j 0 0
    obtain ⟨l,n,_,b⟩ := many j k k
    obtain ⟨i,r,t,c⟩ := many j k l
    have sub : ({i,l,k} : Finset I) ⊆ univ.filter (F j) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases hz with rfl|rfl|rfl <;> assumption
    simpa [r,t,n] using card_le_card sub
  by_contra! bound
  let f (j i : I) : ℕ := if F j i then 1 else 0
  have big : ∑ _j : I, (3 : ℕ) ≤ ∑ j, ∑ i, f j i := by
    apply sum_le_sum
    intro j _
    simpa [f] using three j
  rw [sum_comm] at big
  have small : ∑ i, ∑ j, f j i ≤ ∑ _i : I, (2 : ℕ) := by
    apply sum_le_sum
    intro i _
    have q : (univ.filter fun k => F k i).card ≤ 2 := Nat.le_of_lt_succ (bound i)
    simpa [f] using q
  have : 15 ≤ 10 := by simpa [I] using big.trans small
  omega

theorem turnThird (h : Counter W C R) (n : Roles a b c d e)
    (q : P W U [a,b,c]) (r : P W V [a,b,c]) (x : P W X [a,b]) (y : P W Y [a,b])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (uv : Disjoint U V) (yu : Disjoint Y U) (yv : Disjoint Y V) (xv : X ⊆ V)
    (dir : Edge C R d e T U) : Edge C R d e U V := by
  rcases orient332 h n q r y uv yu yv with good|rev
  · exact good
  exfalso
  have many (l j k : I) : ∃ i, i ≠ j ∧ i ≠ k ∧ Arrow C R d e U V l i := by
    obtain ⟨i,ij,ik,w⟩ := pushTwo (i := l) (j := j) h n q x tu xt xu
      (fun t _ => dir.1 t j) k
    exact ⟨i,ij,ik,(h.rule _ _).1 _ _ (union_subset_union (Subset.refl _)
      (inter_subset_inter xv (Subset.refl _))) w⟩
  obtain ⟨j,sz⟩ := threeAtColumn _ many
  obtain ⟨L,ls,lc⟩ := exists_subset_card_eq sz
  obtain ⟨i,_,il⟩ := exists_mem_notMem_of_card_lt_card
    (show L.card < (univ : Finset I).card by simp [lc,I])
  have dp : P W ((U ∪ (V ∩ C e j)) \ C d i) [d,d,d] := by
    apply (reps (n := 3)).mpr
    apply pick (fun l => C d l ∩ (U ∪ (V ∩ C e j))) lc.ge
      (fun _ _ z => Disjoint.mono inter_subset_left inter_subset_left (h.hd d z))
      (fun _ hl => h.loc (mem_filter.mp (ls hl)).2)
    exact fun l hl => subset_sdiff.mpr ⟨inter_subset_right,
      (h.hd d (show l ≠ i from fun eq => il (eq ▸ hl))).mono_left inter_subset_left⟩
  have ep := allBut (S := V ∪ (U ∩ C d i)) h j (fun l _ => rev.2 l i)
  have off : Disjoint ((U ∪ (V ∩ C e j)) \ C d i) ((V ∪ (U ∩ C d i)) \ C e j) := by
    apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨uz,nd⟩ := mem_sdiff.mp hz
    obtain ⟨vz,ne⟩ := mem_sdiff.mp hy
    exact disjoint_left.mp uv
      ((mem_union.mp uz).resolve_right (fun g => ne (mem_inter.mp g).2))
      ((mem_union.mp vz).resolve_right (fun g => nd (mem_inter.mp g).2))
  have sep : Disjoint Y (((V ∪ (U ∩ C d i)) \ C e j) ∪ ((U ∪ (V ∩ C e j)) \ C d i)) :=
    disjoint_union_right.mpr ⟨(disjoint_union_right.mpr ⟨yv,yu.mono_right inter_subset_left⟩).mono_right
      sdiff_subset,(disjoint_union_right.mpr ⟨yu,yv.mono_right inter_subset_left⟩).mono_right sdiff_subset⟩
  exact no4311 h (rotatingRows (turnRoles n)) ((ep.join dp off.symm).join y sep.symm)

theorem stepCycle (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b]) (q : P W U [a,b]) (r : P W V [a,b])
    (s : P W S [c]) (x : P W X [c])
    (tu : Disjoint T U) (tv : Disjoint T V) (uv : Disjoint U V)
    (ts : Disjoint T S) (tx : Disjoint T X) (us : Disjoint U S)
    (ux : Disjoint U X) (vs : Disjoint V S) (vx : Disjoint V X) (sx : Disjoint S X)
    (dir : Edge C R d e (T ∪ S) (U ∪ X)) : Edge C R d e (U ∪ X) (V ∪ S) := by
  have pt := disjoint_union_right.mpr ⟨tu,tx⟩
  have rv := disjoint_union_right.mpr ⟨uv,us⟩
  exact turnThird h n (q.join x ux) (r.join s vs) r p
    (disjoint_union_left.mpr ⟨pt,disjoint_union_right.mpr ⟨us.symm,sx⟩⟩)
    (disjoint_union_right.mpr ⟨tv.symm,vs⟩)
    (disjoint_union_right.mpr ⟨uv.symm,vx⟩)
    (disjoint_union_left.mpr ⟨rv,disjoint_union_right.mpr ⟨vx.symm,sx.symm⟩⟩)
    pt (disjoint_union_right.mpr ⟨tv,ts⟩) subset_union_left dir

theorem bothCycle (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b]) (q : P W U [a,b]) (r : P W V [a,b])
    (s : P W S [c]) (x : P W X [c])
    (tu : Disjoint T U) (tv : Disjoint T V) (uv : Disjoint U V)
    (ts : Disjoint T S) (tx : Disjoint T X) (us : Disjoint U S)
    (ux : Disjoint U X) (vs : Disjoint V S) (vx : Disjoint V X) (sx : Disjoint S X)
    (i j : I) : ∃ z ∈ T ∪ S, z ∈ C d i ∧ z ∈ C e j := by
  have dis := disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨tu,tx⟩,
    disjoint_union_right.mpr ⟨us.symm,sx⟩⟩
  have vt := disjoint_union_right.mpr ⟨tv.symm,vs⟩
  have vu := disjoint_union_right.mpr ⟨uv.symm,vx⟩
  rcases orient332 h n (p.join s ts) (q.join x ux) r dis vt vu with f|f
  · have f1 := stepCycle h n p q r s x tu tv uv ts tx us ux vs vx sx f
    have f2 := stepCycle h n q r p x s uv tu.symm tv.symm ux us vx vs tx ts sx.symm f1
    have f3 := stepCycle h n r p q s x tv.symm uv.symm tu vs vx ts tx us ux sx f2
    have f4 := stepCycle h n p q r x s tu tv uv tx ts ux us vx vs sx.symm f3
    have f5 := stepCycle h n q r p s x uv tu.symm tv.symm us ux vs vx ts tx sx f4
    exact targetCellsAB h n (r.join x vx) (p.join s ts) q
      (disjoint_union_left.mpr ⟨vt,disjoint_union_right.mpr ⟨tx.symm,sx.symm⟩⟩)
      (disjoint_union_right.mpr ⟨uv,ux⟩) (disjoint_union_right.mpr ⟨tu.symm,us⟩) f5 i j
  exact targetCellsAB h n (q.join x ux) (p.join s ts) r dis.symm vu vt f i j
end
end MmsSpares

open MmsSpares MmsNext MmsGuard MmsCube Finset in
theorem mms_three_three_two_all_triples {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (a b c d e : Fin 5)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (G H : Finset α) (off : Disjoint G H)
    (p : mms_pack_slots W ∅ G ([a,b,c].map fun t => (t,false)))
    (q : mms_pack_slots W ∅ H ([a,a,b,b,c].map fun t => (t,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun t => (t,false)) ∨
    ∀ i j, ∃ z ∈ G, z ∈ C d i ∧ z ∈ C e j := by
  apply or_iff_not_imp_left.mpr
  intro no i j
  have h : Counter W C R := ⟨hd,hr,ok,no⟩
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  have a1 : P W G ([a,b] ++ [c]) := p
  have a2 : P W H [a,a,b,b,c] := q
  have perm : ([0,0,1,1,2] : List I).Perm [0,1,0,1,2] := by decide
  have a3 : P W H (([a,b] ++ [a,b]) ++ [c]) := a2.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,S,g,ts,t,s⟩ := a1.pieces
  obtain ⟨Y,X,u,yx,y,x⟩ := a3.pieces
  obtain ⟨U,V,v,uv,b1,b2⟩ := y.pieces
  have tx := Disjoint.mono (subset_union_left.trans g) (subset_union_right.trans u) off
  have ss := Disjoint.mono (subset_union_right.trans g) (subset_union_right.trans u) off
  have sep := Disjoint.mono g (v.trans (subset_union_left.trans u)) off
  obtain ⟨ty,sy⟩ := disjoint_union_left.mp sep
  obtain ⟨z,hz,w⟩ := bothCycle h n t b1 b2 s x (ty.mono_right subset_union_left)
    (ty.mono_right subset_union_right) uv ts tx (sy.symm.mono_left subset_union_left)
    (yx.mono_left (subset_union_left.trans v)) (sy.symm.mono_left subset_union_right)
    (yx.mono_left (subset_union_right.trans v)) ss i j
  exact ⟨z,g hz,w⟩
