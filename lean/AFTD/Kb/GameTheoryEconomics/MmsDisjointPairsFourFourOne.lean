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
import AFTD.Kb.GameTheoryEconomics.MmsSpareStrictOrFiveFive

/-!
# mms_disjoint_pairs_four_four_one

Topic: fair_division   Node: 0fcf64d41fd5

Provenance: helper lemma. OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. Further steps in the disjoint-pairs condition. See state/campaigns/subadditive_half_mms_five/extras.md and square.md, experiments 83441, 83459 and 83472.

On a finite set each of five rows has five internally disjoint classes, each equipped with a monotone self-dual rule. Wins are arbitrary except that any accepted subset of a class must win for its row. For five distinct rows a,b,c,d,e assume four wins each of a,b fit disjointly in G. Then either there is a disjoint win for each row, or one of the pairs a,b and d,e has four disjoint wins each together with a ninth disjoint win for a third row.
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

def Extra (W : I → Finset α → Prop) (d e : I) : Prop :=
  ∃ i, i ≠ d ∧ i ≠ e ∧ P W univ [d,d,d,d,e,e,e,e,i]

theorem flipExtra (x : Extra W d e) : Extra W e d := by
  obtain ⟨i,id,ie,p⟩ := x
  have perm : ([0,0,0,0,1,1,1,1,2] : List I).Perm [1,1,1,1,0,0,0,0,2] := by decide
  exact ⟨i,ie,id,p.shuffle (perm.map ![d,e,i,d,e])⟩

theorem twoSingles (h : Counter W C R) (n : Roles a b c d e) (ban : ¬ Extra W d e)
    (id : i ≠ d) (ie : i ≠ e) (jd : j ≠ d) (je : j ≠ e)
    (p : P W G ([a,b,c] ++ ([a,b,c] ++ [i,j]))) : False := by
  obtain ⟨T,M,_,tm,t,m⟩ := p.pieces
  obtain ⟨U,L,ul,off,u,l⟩ := m.pieces
  have z : P W L ([i] ++ [j]) := l
  obtain ⟨X,Y,sub,xy,x,y⟩ := z.pieces
  have sp : Spare W d e X := fun S xs w => ban ⟨i,id,ie,((w.join x xs.symm).up (subset_univ _))⟩
  have sq : Spare W d e Y := fun S ys w => ban ⟨j,jd,je,((w.join y ys.symm).up (subset_univ _))⟩
  have ut := tm.symm.mono_left (subset_union_left.trans ul)
  have lt := tm.symm.mono_left (subset_union_right.trans ul)
  have xs := subset_union_left.trans sub
  have ys := subset_union_right.trans sub
  exact twoSpares h n t u sp sq ut.symm (lt.mono_left xs) (off.symm.mono_left xs)
    (lt.mono_left ys) (off.symm.mono_left ys) xy

theorem noExtra422 (h : Counter W C R) (n : Roles a b c d e) (ban : ¬ Extra W d e)
    (p : P W G [a,a,a,a,b,b,c,c]) : False := by
  have perm : ([0,0,0,0,1,1,2,2] : List I).Perm [0,1,2,0,1,2,0,0] := by decide
  have r := n
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := r
  exact twoSingles h n ban ad ae ad ae (p.shuffle (perm.map ![a,b,c,d,e]))

theorem noExtra332 (h : Counter W C R) (n : Roles a b c d e) (ban : ¬ Extra W d e)
    (p : P W G [a,a,a,b,b,b,c,c]) : False := by
  have perm : ([0,0,0,1,1,1,2,2] : List I).Perm [0,1,2,0,1,2,0,1] := by decide
  have r := n
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := r
  exact twoSingles h n ban ad ae bd be (p.shuffle (perm.map ![a,b,c,d,e]))

theorem cutForTwo (h : Counter W C R) (n : Roles a b c d e) (ban : ¬ Extra W d e)
    (p : P W T [a,a,b,b]) : P W T [c,c] := by
  have no4 : ¬ P W (univ \ T) (List.replicate 4 c) := by
    intro w
    obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
    have n' : Roles c a b d e := ⟨ac.symm,bc.symm,cd,ce,ab,ad,ae,bd,be,de⟩
    exact noExtra422 h n' ban (w.join p sdiff_disjoint)
  obtain ⟨_,_,_,r⟩ := hits (m := 2) h c _ rfl no4
  exact r.up inter_subset_right

theorem noTen (h : Counter W C R) (n : Roles a b c d e) (ban : ¬ Extra W d e)
    (p : Ten W a b) : False := by
  have perm : ([0,0,0,0,0,1,1,1,1,1] : List I).Perm [0,0,0,1,1,1,0,0,1,1] := by decide
  have raw : P W univ ([a,a,a,b,b,b] ++ [a,a,b,b]) := P.shuffle p (perm.map ![a,b,c,d,e])
  obtain ⟨T,U,_,tu,t,u⟩ := raw.pieces
  exact noExtra332 h n ban (t.join (cutForTwo h n ban u) tu)

theorem nextNine (h : Counter W C R) (n : Roles a b c d e) (ban : ¬ Extra W d e)
    (opp : ¬ Extra W a b) (p : P W G [a,a,a,a,a,b,b,b,b]) :
    ∃ H ⊂ G, Nine W d e H := by
  have perm : ([0,0,0,0,0,1,1,1,1] : List I).Perm [0,0,0,1,1,0,0,1,1] := by decide
  have raw : P W G ([a,a,a,b,b] ++ [a,a,b,b]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,U,sub,tu,t,u⟩ := raw.pieces
  have r : P W G [a,a,a,b,b,c,c] := (t.join (cutForTwo h n ban u) tu).up sub
  have copy := n
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := copy
  have n' : Roles d e c a b :=
    ⟨de,cd.symm,ad.symm,bd.symm,ce.symm,ae.symm,be.symm,ac.symm,bc.symm,ab⟩
  exact (squeeze322 h n r (fun w => ban ⟨a,ad,ae,w⟩)).resolve_left (noTen h n' opp)

theorem switchNine (h : Counter W C R) (n : Roles a b c d e) (ban : ¬ Extra W d e)
    (opp : ¬ Extra W a b) (p : Nine W a b G) :
    ∃ H ⊂ G, Nine W d e H := by
  rcases p with x|x
  · exact nextNine h n ban opp x
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles b a c d e := ⟨ab.symm,bc,bd,be,ac,ad,ae,cd,ce,de⟩
  exact nextNine h n' ban (fun w => opp (flipExtra w)) x

theorem eitherExtra (h : Counter W C R) (n : Roles a b c d e)
    (p : Square W a b G) : Extra W a b ∨ Extra W d e := by
  by_contra! no
  let test := fun S => Nine W a b S ∨ Nine W d e S
  have initial : test univ := by
    rcases disjointPairs h n p with z|z
    · exact .inl (.inl z)
    exact .inr (.inl z)
  obtain ⟨M,mg,lo⟩ := exists_min_image ((univ : Finset (Finset α)).filter test) Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,initial⟩⟩
  have mn : ∀ H ⊂ M, test H → False := fun H sub t => (not_lt_of_ge
    (lo H (mem_filter.mpr ⟨mem_univ _,t⟩))) (card_lt_card sub)
  rcases (mem_filter.mp mg).2 with w|w
  · obtain ⟨H,s,z⟩ := switchNine h n no.2 no.1 w
    exact mn H s (.inr z)
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles d e c a b :=
    ⟨de,cd.symm,ad.symm,bd.symm,ce.symm,ae.symm,be.symm,ac.symm,bc.symm,ab⟩
  obtain ⟨H,s,z⟩ := switchNine h n' no.1 no.2 w
  exact mn H s (.inl z)
end
end MmsSpares


open MmsNext MmsGuard MmsCube MmsSpares

theorem mms_disjoint_pairs_four_four_one {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (G : Finset α) (a b c d e : Fin 5)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (p : mms_pack_slots W ∅ G ([a,a,a,a,b,b,b,b].map fun x => (x,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)) ∨
    (∃ i, i ≠ a ∧ i ≠ b ∧
      mms_pack_slots W ∅ Finset.univ ([a,a,a,a,b,b,b,b,i].map fun x => (x,false))) ∨
    (∃ i, i ≠ d ∧ i ≠ e ∧
      mms_pack_slots W ∅ Finset.univ ([d,d,d,d,e,e,e,e,i].map fun x => (x,false))) := by
  by_cases w : P W Finset.univ [0,1,2,3,4]
  · exact .inl w
  have h : Counter W C R := ⟨hd,hr,ok,w⟩
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  exact .inr (eitherExtra (G := G) h n p)
