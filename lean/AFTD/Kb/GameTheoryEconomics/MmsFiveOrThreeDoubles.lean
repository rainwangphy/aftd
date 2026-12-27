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

/-!
# mms_five_or_three_doubles

Topic: fair_division   Node: 661752aa9dbb

Provenance: helper lemma. OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/extras.md and seven.md, experiments 83503 and 83504.

On a finite set each of five rows has five internally disjoint classes, each equipped with a monotone self-dual rule. Wins are arbitrary except that any accepted subset of a class must win for its row. Suppose four wins each on two distinct rows fit disjointly. Then there is a disjoint win for each row or there are five distinct rows i,j,k,l,m and a single region S with disjoint wins i,i,j,j,k such that l can win twice disjointly outside S and so can m separately.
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


def Seven (W : I → Finset α → Prop) :=
  ∃ a b c d e, Roles a b c d e ∧ ∃ S, P W S [a,a,b,b,c] ∧
      P W (univ \ S) [d,d] ∧ P W (univ \ S) [e,e]

theorem bothOutside (low : Low W) (h : Counter W C R) (n : Roles a b c d e)
    (mn : ∀ H ⊂ G, Stock W H → False) (t : P W T [a,a,b,b])
    (ts : Disjoint T S) (sub : T ∪ S ⊆ G) : P W (univ \ S) [d,d] := by
  by_contra bad
  obtain ⟨_,_,_,w⟩ := hits (m := 4) h d S rfl bad
  have fourD : P W S [d,d,d,d] := w.up inter_subset_right
  rw [union_comm] at sub
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles d a b c e := ⟨ad.symm,bd.symm,cd.symm,de,ab,ac,ae,bc,be,ce⟩
  obtain ⟨H,hm,r⟩ := down422 low h n' ((fourD.join t ts.symm).up sub)
  have stock : Stock W H := ⟨c,e,d,a,b,rotatingRows n',r⟩
  exact mn H hm stock

theorem sevenFromStock (h : Counter W C R) (init : Stock W G) : Seven W := by
  by_contra no
  have low : Low W := fun _ hi => no (commonFive h hi)
  obtain ⟨M,mg,lo⟩ := exists_min_image ((univ : Finset (Finset α)).filter (Stock W)) Finset.card
    ⟨_,mem_filter.mpr ⟨mem_univ _,init⟩⟩
  obtain ⟨a,b,c,d,e,n,p⟩ := (mem_filter.mp mg).2
  have perm : ([0,0,0,0,1,1,1,1,2] : List I).Perm [0,0,1,1,0,0,1,1,2] := by decide
  have raw : P W M ([a,a,b,b] ++ [a,a,b,b,c]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,S,sub,ts,t,s⟩ := raw.pieces
  have mn : ∀ H ⊂ M, Stock W H → False := fun H sub hh => (not_lt_of_ge
    (lo H (mem_filter.mpr ⟨mem_univ _,hh⟩))) (card_lt_card sub)
  exact no ⟨a,b,c,d,e,n,S,s,bothOutside low h n mn t ts sub,
    bothOutside low h (turnRoles n) mn t ts sub⟩

theorem sevenFromExtra (h : Counter W C R) (ab : a ≠ b) (x : Extra W a b) : Seven W := by
  obtain ⟨c,ca,cb,p⟩ := x
  have fill : ∀ a b c : Fin 5, ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d := by decide
  obtain ⟨d,ad,bd,cd⟩ := fill a b c
  obtain ⟨e,_,ae,be,ce,de⟩ := missing ab ca.symm ad cb.symm bd cd
  exact sevenFromStock (G := univ) h
    ⟨a,b,c,d,e,⟨ab,ca.symm,ad,ae,cb.symm,bd,be,cd,ce,de⟩,p⟩

theorem selectThree (d e : I) (de : d ≠ e) : ∃ a b c : I, Roles a b c d e := by
  obtain ⟨a,da,ea⟩ := (show ∀ d e : I, ∃ a, d ≠ a ∧ e ≠ a by decide) d e
  obtain ⟨b,db,eb,ab⟩ := (show ∀ d e a : I, ∃ b, d ≠ b ∧ e ≠ b ∧ a ≠ b by decide) d e a
  obtain ⟨c,_,dc,ec,ac,bc⟩ := missing de da db ea eb ab
  exact ⟨a,b,c,⟨ab,ac,da.symm,ea.symm,bc,db.symm,eb.symm,dc.symm,ec.symm,de⟩⟩

theorem sevenFromSquare (h : Counter W C R) (ab : a ≠ b) (p : Square W a b G) : Seven W := by
  obtain ⟨c,d,e,n⟩ := selectThree a b ab
  have r := n
  obtain ⟨cd,ce,ca,cb,de,da,db,ea,eb,_⟩ := r
  have n' : Roles a b c d e :=
    ⟨ab,ca.symm,da.symm,ea.symm,cb.symm,db.symm,eb.symm,cd,ce,de⟩
  rcases eitherExtra h n' p with x|x
  · exact sevenFromExtra h ab x
  exact sevenFromExtra h de x
end
end MmsSpares

open MmsNext MmsGuard MmsCube MmsSpares

theorem mms_five_or_three_doubles {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (G : Finset α) (a b : Fin 5)
    (ab : a ≠ b) (p : mms_pack_slots W ∅ G ([a,a,a,a,b,b,b,b].map fun x => (x,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)) ∨
    ∃ i j k l m : Fin 5, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ i ≠ m ∧ j ≠ k ∧ j ≠ l ∧ j ≠ m ∧
      k ≠ l ∧ k ≠ m ∧ l ≠ m ∧ ∃ S : Finset α,
      mms_pack_slots W ∅ S ([i,i,j,j,k].map fun x => (x,false)) ∧
      mms_pack_slots W ∅ (Finset.univ \ S) ([l,l].map fun x => (x,false)) ∧
      mms_pack_slots W ∅ (Finset.univ \ S) ([m,m].map fun x => (x,false)) := by
  by_cases w : P W Finset.univ [0,1,2,3,4]
  · exact .inl w
  have h : Counter W C R := ⟨hd,hr,ok,w⟩
  obtain ⟨i,j,k,l,m,⟨u,v,w,x,y,z,r,s,t,o⟩,q⟩ := sevenFromSquare (G := G) h ab p
  exact .inr ⟨i,j,k,l,m,u,v,w,x,y,z,r,s,t,o,q⟩
