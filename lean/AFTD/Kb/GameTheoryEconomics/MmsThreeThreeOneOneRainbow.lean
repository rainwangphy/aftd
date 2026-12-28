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

/-!
# mms_three_three_one_one_rainbow

Topic: fair_division   Node: c3bfa042a369

Provenance: helper lemma. Step toward subadditive_half_mms_five. OP-4106, IN-3060. See state/campaigns/subadditive_half_mms_five/guarded.md. Compare arXiv:2502.05141 and arXiv:2612.31277 §4, subadditive_half_mms_five_triples and the seven-slot test with a qualifying remainder in subadditive_half_mms_five_seven_remainder.

On a finite ground set five rows have five disjoint classes each, with monotone self-dual rules. Every accepted subset of a class wins for its row. If a pool carries eight disjoint wins on four distinct rows in counts 3,3,1,1, then the whole ground set admits one disjoint win for each row.
-/

set_option maxHeartbeats 1300000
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



variable {F : I → Finset α → Prop}

omit [Fintype α] in
theorem changeWins {L : List I} (inc : ∀ i S, F i S → W i S) (p : P F G L) : P W G L := by
  induction L generalizing G with
  | nil => exact True.intro
  | cons i L ih =>
    change mms_pack_slots F ∅ G ((i,false) :: L.map fun t => (t,false)) at p
    obtain ⟨S,s,v,f,z⟩ := p
    exact ⟨S,s,inc i _ v,f,ih z⟩

theorem pushTwoAASpare (low : Low F) (hc : Counter F C R) (h : Counter W C R) (n : Roles a b c d e)
    (q : P W U [a,b,c]) (x : P F X [a,a])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (wins : ∀ l, l ≠ i → Arrow C R d e T U l j) (r : I) :
    ∃ k, k ≠ j ∧ k ≠ r ∧ Arrow C R d e U X i k := by
  by_contra! no
  have dp := allBut (S := T ∪ (U ∩ C e j)) hc i wins
  have ep : P F ((U ∪ (C d i \ X)) \ C e j) [e,e,e] := by
    apply (reps (n := 3)).mpr
    have size := (show ∀ j r : I, 3 ≤ ((univ.erase j).erase r).card by decide) j r
    apply pick (fun k => C e k ∩ (U ∪ (C d i \ X))) size
      (fun _ _ z => Disjoint.mono inter_subset_left inter_subset_left (h.hd e z))
    · intro k hk
      obtain ⟨kr,hk⟩ := mem_erase.mp hk
      exact hc.loc (initial h n q i k (no k (mem_erase.mp hk).1 kr))
    exact fun _ hk => subset_sdiff.mpr ⟨inter_subset_right,
      Disjoint.mono_left inter_subset_left (h.hd e (mem_erase.mp (mem_erase.mp hk).2).1)⟩

  have off : Disjoint ((T ∪ (U ∩ C e j)) \ C d i) ((U ∪ (C d i \ X)) \ C e j) := by
    apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨uz,nd⟩ := mem_sdiff.mp hz
    obtain ⟨vz,ne⟩ := mem_sdiff.mp hy
    exact disjoint_left.mp tu
      ((mem_union.mp uz).resolve_right (fun g => ne (mem_inter.mp g).2))
      ((mem_union.mp vz).resolve_right (fun g => nd (mem_sdiff.mp g).1))
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles d e a b c :=
    ⟨de,ad.symm,bd.symm,cd.symm,ae.symm,be.symm,ce.symm,ab,ac,bc⟩
  have sep : Disjoint X (((T ∪ (U ∩ C e j)) \ C d i) ∪ ((U ∪ (C d i \ X)) \ C e j)) :=
    disjoint_union_right.mpr
      ⟨(disjoint_union_right.mpr ⟨xt,xu.mono_right inter_subset_left⟩).mono_right sdiff_subset,
        (disjoint_union_right.mpr ⟨xu,disjoint_sdiff⟩).mono_right sdiff_subset⟩
  obtain ⟨H,_,w⟩ := down432 hc n' ((dp.join ep off).join x sep.symm)
  exact low H w

theorem propagateAASpare (low : Low F) (hc : Counter F C R) (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (x : P F X [a,a])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (wins : ∀ l, l ≠ i → Arrow C R d e T U l j) (k : I) : Arrow C R e d T U k i := by
  obtain ⟨l,_,ne,w⟩ := pushTwoAASpare low hc h n q x tu xt xu wins k
  exact step h n p tu xt.symm w ne.symm

theorem allArrowsAASpare (low : Low F) (hc : Counter F C R) (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (x : P F X [a,a])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (wins : ∀ l, l ≠ i → Arrow C R d e T U l j) : Edge C R d e T U := by
  have e0 := propagateAASpare low hc h n p q x tu xt xu wins
  have full (k l) : Arrow C R d e T U k l :=
    propagateAASpare low hc h (turnRoles n) p q x tu xt xu (fun s _ => e0 s) k
  exact ⟨full,fun k _ => propagateAASpare low hc h n p q x tu xt xu (fun s _ => full s 0) k⟩

theorem orient422Spare (low : Low F) (hc : Counter F C R) (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (x : P F X [a,a])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U) :
    Edge C R d e T U ∨ Edge C R d e U T := by
  by_cases f : ∀ i, Arrow C R d e T U i 0
  · exact .inl (allArrowsAASpare (i := 0) low hc h n p q x tu xt xu (fun s _ => f s))
  obtain ⟨i,no⟩ := not_forall.mp f
  exact .inr (allArrowsAASpare low hc h n q p x tu.symm xu xt (reverseAll h n p q tu no))


theorem edgeOffThree (low : Low F) (hc : Counter F C R) (h : Counter W C R)
    (n : Roles a b c d e) (q : P W U [a,b,c])
    (tu : Disjoint T U) (x : P F X [a,a]) (w : F a S)
    (xt : Disjoint X T) (xu : Disjoint X U) (xs : Disjoint X S)
    (ts : Disjoint T S) (us : Disjoint U S) (edge : Edge C R d e T U) : False := by
  have ex (l : I) : ∃ r, ¬ Arrow C R e d U (T ∪ S) r l := by
    by_contra! all
    have sq := reverseSquare (crossColumn hc tu.symm (Subset.refl _) (S := S)
      (d := e) (e := d) (i := 0) (j := l) (fun r _ => all r) (fun r _ => edge.1 r 0))
    have off : Disjoint (U ∪ T ∪ (S ∩ C d l)) X :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨xu.symm,xt.symm⟩,
        xs.symm.mono_left inter_subset_left⟩
    exact no442 hc (rotatingRows n) (sq.join x off)
  choose f hf using ex
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles b c a d e := ⟨bc,ab.symm,bd,be,ac.symm,cd,ce,ad,ae,de⟩
  exact guardedFive hc low n' tu ts us w 0 f (fun _ => 0)
    (fun l _ => initial h (turnRoles ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩) q _ _ (hf l))
    (fun r => (h.rule _ _).1 _ _ subset_union_left (edge.2 r 0)) (fun _ ne => ne.symm)

theorem threeSpare (low : Low F) (hc : Counter F C R) (h : Counter W C R)
    (n : Roles a b c d e) (p : P W T [a,b,c]) (q : P W U [a,b,c])
    (tu : Disjoint T U) (v : P F V [a,a,a]) (vt : Disjoint V T) (vu : Disjoint V U) :
    False := by
  have raw : P F V ([a,a] ++ [a]) := v
  obtain ⟨X,Y,sub,xy,x,y⟩ := raw.pieces
  obtain ⟨S,sy,w,_⟩ := (show mms_pack_slots F ∅ Y [(a,false)] from y)
  have xv := subset_union_left.trans sub
  have sv := sy.trans (subset_union_right.trans sub)
  have xt := vt.mono_left xv
  have xu := vu.mono_left xv
  have ts := vt.symm.mono_right sv
  have us := vu.symm.mono_right sv
  rcases orient422Spare low hc h n p q x tu xt xu with z|z
  · exact edgeOffThree low hc h n q tu x w xt xu (xy.mono_right sy) ts us z
  exact edgeOffThree low hc h n p tu.symm x w xu xt (xy.mono_right sy) us ts z

theorem fourToFiveCertified (h : Counter W C R) (hc : Counter F C R) (n : Roles a b c d e)
    (p : P W T [a,b,c,d]) : P F T [e,e,e,e,e] := by
  have raw : P W T ([a,b,c] ++ [d]) := p
  obtain ⟨H,K,hk,sep,q,u⟩ := raw.pieces
  obtain ⟨D,ds,wd,_,_⟩ := (show mms_pack_slots W ∅ K [(d,false)] from u)
  exact fifth hc (fun _ => h.cover n q wd (sep.mono_right ds) (subset_union_left.trans hk)
    (fun z hz _ => hk (mem_union_right _ (ds hz))))

theorem repeatedPair (low : Low F) (hc : Counter F C R) (h : Counter W C R)
    (inc : ∀ i S, F i S → W i S) (n : Roles a b c d e)
    (p : P W G [a,a,a,b,b,b,c,d]) : False := by
  have perm : ([0,0,0,1,1,1,2,3] : List I).Perm [0,1,2,3,0,1,0,1] := by decide
  have r : P W G ([a,b,c,d] ++ [a,b,a,b]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,U,_,tu,t,u⟩ := r.pieces
  have q : P F T ([e,e,e] ++ [e,e]) := fourToFiveCertified h hc n t
  obtain ⟨V,Z,vz,off,v,z⟩ := q.pieces
  have ord : ([4,4,0,1,0,1] : List I).Perm [4,0,1,4,0,1] := by decide
  have w : P W (Z ∪ U) ([e,a,b] ++ [e,a,b]) := ((changeWins inc z).join u
    (tu.mono_left (subset_union_right.trans vz))).shuffle (ord.map ![a,b,c,d,e])
  obtain ⟨A,B,sub,ab,a',b'⟩ := w.pieces
  have sep : Disjoint V (Z ∪ U) := disjoint_union_right.mpr
    ⟨off,tu.mono_left (subset_union_left.trans vz)⟩
  obtain ⟨ab',ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles e a b c d := ⟨ae.symm,be.symm,ce.symm,de.symm,ab',ac,ad,bc,bd,cd⟩
  exact threeSpare low hc h n' a' b' ab v (sep.mono_right (subset_union_left.trans sub))
    (sep.mono_right (subset_union_right.trans sub))
end
end MmsSpares

open MmsSpares MmsNext MmsGuard MmsCube Finset in
theorem mms_three_three_one_one_rainbow {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (G : Finset α) (a b c d : Fin 5)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (p : mms_pack_slots W ∅ G ([a,a,a,b,b,b,c,d].map fun t => (t,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun t => (t,false)) := by
  by_contra miss
  have h : Counter W C R := ⟨hd,hr,ok,miss⟩
  let F := fun i S => ∃ j, S ⊆ C i j ∧ R i j S
  have inc : ∀ i S, F i S → W i S := by
    rintro i S ⟨j,s,r⟩
    exact ok i j S s r
  have hc : Counter F C R :=
    ⟨hd,hr,fun _ j _ s r => ⟨j,s,r⟩,fun z => h.miss (changeWins inc z)⟩
  obtain ⟨e,_,ae,be,ce,de⟩ := missing ab ac ad bc bd cd
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  exact repeatedPair (noHigh hc (fun _ _ w => w)) hc h inc n p
