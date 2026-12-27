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

/-!
# mms_minimum_five_four_one

Topic: fair_division   Node: 64b1d328da8f

Provenance: helper lemma. OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/extras.md and seven.md, experiments 83503 and 83504.

On a finite set each of five rows has five internally disjoint classes, each equipped with a monotone self-dual rule. Wins are arbitrary except that any accepted subset of a class must win for its row. Suppose disjoint wins in counts 5,4,1 fit on three distinct rows. Then either all five rows have disjoint wins or there are five distinct rows i,j,k,l,m and a single region S giving disjoint wins i,i,j,j,k such that l has two disjoint wins outside S and m separately has two disjoint wins outside S.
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

theorem down432 (h : Counter W C R) (n : Roles a b c d e)
    (p : P W G [a,a,a,a,b,b,b,c,c]) :
    ∃ H ⊂ G, High W H := by
  have r : P W G ([a] ++ [a,a,a,b,b,b,c,c]) := p
  obtain ⟨T,U,sub,off,t,u⟩ := r.pieces
  obtain ⟨M,ms,m,_⟩ := strictExchange h n u
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  refine ⟨T ∪ M,⟨(union_subset_union (Subset.refl _) ms.1).trans sub,?_⟩,
      d,e,a,b,c,⟨de,ad.symm,bd.symm,cd.symm,ae.symm,be.symm,ce.symm,ab,ac,bc⟩,?_⟩
  · intro g
    exact ms.2 fun _ hz => (mem_union.mp (g (sub (mem_union_right T hz)))).resolve_left
      (disjoint_left.mp off.symm hz)
  rw [union_comm]
  exact m.join t (off.symm.mono_left ms.1)

theorem outsideTwo (h : Counter W C R) (n : Roles a b c d e)
    (mn : ∀ H ⊆ G, High W H → G ⊆ H)
    (t : P W T [a,a,a,b,b]) (_s : P W S [a,a,b,b,c]) (ts : Disjoint T S)
    (sub : T ∪ S ⊆ G) : P W (univ \ S) [d,d] := by
  by_contra no
  obtain ⟨_,_,_,w⟩ := hits (m := 4) h d S rfl no
  have x : P W S [d,d,d,d] := w.up inter_subset_right
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles d a b c e := ⟨ad.symm,bd.symm,cd.symm,de,ab,ac,ae,bc,be,ce⟩
  rw [union_comm] at sub
  obtain ⟨H,sm,r⟩ := down432 h n' ((x.join t ts.symm).up sub)
  exact sm.2 (mn H sm.1 r)

theorem commonFive (h : Counter W C R) (init : High W G) :
    ∃ a b c d e, Roles a b c d e ∧ ∃ S, P W S [a,a,b,b,c] ∧
      P W (univ \ S) [d,d] ∧ P W (univ \ S) [e,e] := by
  obtain ⟨M,mg,lo⟩ := exists_min_image ((univ : Finset (Finset α)).filter (High W)) Finset.card
    ⟨_,mem_filter.mpr ⟨mem_univ _,init⟩⟩
  have mn : ∀ H ⊆ M, High W H → M ⊆ H := fun H sub hh =>
    (eq_of_subset_of_card_le sub (lo H (mem_filter.mpr ⟨mem_univ _,hh⟩))).symm.subset
  obtain ⟨a,b,c,d,e,n,p⟩ := (mem_filter.mp mg).2
  have perm : ([0,0,0,0,0,1,1,1,1,2] : List I).Perm [0,0,0,1,1,0,0,1,1,2] := by decide
  have raw : P W M ([a,a,a,b,b] ++ [a,a,b,b,c]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,S,sub,ts,t,s⟩ := raw.pieces
  exact ⟨a,b,c,d,e,n,S,s,outsideTwo h n mn t s ts sub,
    outsideTwo h (turnRoles n) mn t s ts sub⟩
end
end MmsSpares

open MmsNext MmsGuard MmsCube MmsSpares

theorem mms_minimum_five_four_one {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (G : Finset α) (a b c d e : Fin 5)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (p : mms_pack_slots W ∅ G ([a,a,a,a,a,b,b,b,b,c].map fun x => (x,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)) ∨
    ∃ i j k l m : Fin 5, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ i ≠ m ∧ j ≠ k ∧ j ≠ l ∧ j ≠ m ∧
      k ≠ l ∧ k ≠ m ∧ l ≠ m ∧ ∃ S : Finset α,
      mms_pack_slots W ∅ S ([i,i,j,j,k].map fun x => (x,false)) ∧
      mms_pack_slots W ∅ (Finset.univ \ S) ([l,l].map fun x => (x,false)) ∧
      mms_pack_slots W ∅ (Finset.univ \ S) ([m,m].map fun x => (x,false)) := by
  by_cases w : P W Finset.univ [0,1,2,3,4]
  · exact .inl w
  have h : Counter W C R := ⟨hd,hr,ok,w⟩
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  obtain ⟨i,j,k,l,m,⟨u,v,w,x,y,z,r,s,t,o⟩,q⟩ := commonFive (G := G) h ⟨a,b,c,d,e,n,p⟩
  exact .inr ⟨i,j,k,l,m,u,v,w,x,y,z,r,s,t,o,q⟩
