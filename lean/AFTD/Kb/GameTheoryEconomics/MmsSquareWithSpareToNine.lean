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
# mms_square_with_spare_to_nine

Topic: fair_division   Node: 36713664c0e5

Provenance: helper lemma. OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/two_grids.md. Combines the pair descent in mms_disjoint_pairs_five_four with the new local square and the directed 422 proof. The strong edge proof adapts mms_four_two_two_strict_exchange. Compare the AFTD four-candidate result 2026-12-23-op-4106-12 and the previous grid and disjoint-pair tests.

Take five rows a,b,c,d,e, each with five internally disjoint classes carrying monotone self-dual rules. Each accepted subset of a class wins for its row. Other wins are allowed. Suppose G holds four d and four e wins disjointly and some a label accepts a set S disjoint from G. Then at least one of the following holds. There are disjoint wins on all five rows, a disjoint packing of four a, three c and two b or four c, three a and two b anywhere, or a disjoint packing of five a and four c within G union S.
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



def ThinSide (W : I → Finset α → Prop) (a d e : I) :=
  (∀ G, ¬ P W G [d,d,d,d,e,e,e,a,a]) ∧ (∀ G, ¬ P W G [e,e,e,e,d,d,d,a,a])

theorem pushTwoSide (low : ThinSide W a d e) (h : Counter W C R) (n : Roles a b c d e)
    (q : P W U [a,b,c]) (x : P W X [a,a])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (wins : ∀ l, l ≠ i → Arrow C R d e T U l j) (r : I) :
    ∃ k, k ≠ j ∧ k ≠ r ∧ Arrow C R d e U X i k := by
  by_contra! no
  have dp := allBut (S := T ∪ (U ∩ C e j)) h i wins
  have ep : P W ((U ∪ (C d i \ X)) \ C e j) [e,e,e] := by
    apply (reps (n := 3)).mpr
    have size := (show ∀ j r : I, 3 ≤ ((univ.erase j).erase r).card by decide) j r
    apply pick (fun k => C e k ∩ (U ∪ (C d i \ X))) size
      (fun _ _ z => Disjoint.mono inter_subset_left inter_subset_left (h.hd e z))
    · intro k hk
      obtain ⟨kr,hk⟩ := mem_erase.mp hk
      exact h.loc (initial h n q i k (no k (mem_erase.mp hk).1 kr))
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
  have sep : Disjoint X (((T ∪ (U ∩ C e j)) \ C d i) ∪ ((U ∪ (C d i \ X)) \ C e j)) :=
    disjoint_union_right.mpr
      ⟨(disjoint_union_right.mpr ⟨xt,xu.mono_right inter_subset_left⟩).mono_right sdiff_subset,
        (disjoint_union_right.mpr ⟨xu,disjoint_sdiff⟩).mono_right sdiff_subset⟩
  exact low.1 _ ((dp.join ep off).join x sep.symm)

theorem propagateSide (low : ThinSide W a d e) (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (x : P W X [a,a])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (wins : ∀ l, l ≠ i → Arrow C R d e T U l j) (k : I) : Arrow C R e d T U k i := by
  obtain ⟨l,_,ne,w⟩ := pushTwoSide low h n q x tu xt xu wins k
  exact step h n p tu xt.symm w ne.symm

theorem allArrowsSide (low : ThinSide W a d e) (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (x : P W X [a,a])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (wins : ∀ l, l ≠ i → Arrow C R d e T U l j) : Edge C R d e T U := by
  have e0 := propagateSide low h n p q x tu xt xu wins
  have full (k l) : Arrow C R d e T U k l :=
    propagateSide ⟨low.2,low.1⟩ h (turnRoles n) p q x tu xt xu (fun s _ => e0 s) k
  exact ⟨full,fun k _ => propagateSide low h n p q x tu xt xu (fun s _ => full s 0) k⟩

theorem orientSide (low : ThinSide W a d e) (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (x : P W X [a,a])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U) :
    Edge C R d e T U ∨ Edge C R d e U T := by
  by_cases f : ∀ i, Arrow C R d e T U i 0
  · exact .inl (allArrowsSide (i := 0) low h n p q x tu xt xu (fun s _ => f s))
  obtain ⟨i,no⟩ := not_forall.mp f
  exact .inr (allArrowsSide low h n q p x tu.symm xu xt (reverseAll h n p q tu no))



theorem directedSide (low : ThinSide W a d e) (h : Counter W C R) (n : Roles a b c d e)
    (q : P W U [a,b,c]) (x : P W X [a,a])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (ar : Edge C R d e T U) :
    (∀ i, R d i (T ∪ U)) ∧ P W (T ∪ U ∪ X) [d,d,d,d,d,e,e,e,e] := by
  have dp := fifth (e := d) (S := T ∪ (U ∩ C e 0)) h (fun i => ar.1 i 0)
  have ep : P W ((U ∪ X) \ C e 0) [e,e,e,e] := by
    apply allBut h 0
    intro l _
    obtain ⟨k,_,_,w⟩ := pushTwoSide (i := l) ⟨low.2,low.1⟩ h (turnRoles n) q x tu xt xu
      (fun s _ => ar.2 s 0) 0
    exact (h.rule e l).1 _ _ (union_subset_union (Subset.refl _) inter_subset_left) w
  have off : Disjoint (T ∪ (U ∩ C e 0)) ((U ∪ X) \ C e 0) :=
    disjoint_union_left.mpr
      ⟨(disjoint_union_right.mpr ⟨tu,xt.symm⟩).mono_right sdiff_subset,
        disjoint_sdiff.mono_left inter_subset_right⟩
  exact ⟨fun i => (h.rule d i).1 _ _ (union_subset_union (Subset.refl _) inter_subset_left)
    (ar.1 i 0), (dp.join ep off).up (union_subset
    ((union_subset_union (Subset.refl _) inter_subset_left).trans subset_union_left)
    (sdiff_subset.trans (union_subset_union subset_union_right (Subset.refl _))))⟩

theorem sideEffect (low : ThinSide W a d e) (h : Counter W C R) (n : Roles a b c d e)
    (w : P W G [a,a,b,b,c,c]) (x : P W X [a,a]) (off : Disjoint X G) :
    (∀ i, R d i G) ∧ P W (G ∪ X) [d,d,d,d,d,e,e,e,e] := by
  have perm : ([0,0,1,1,2,2] : List I).Perm [0,1,2,0,1,2] := by decide
  have r : P W G ([a,b,c] ++ [a,b,c]) := w.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,U,sub,tu,t,u⟩ := r.pieces
  have xt := off.mono_right (subset_union_left.trans sub)
  have xu := off.mono_right (subset_union_right.trans sub)
  have y : (∀ i, R d i (T ∪ U)) ∧ P W (T ∪ U ∪ X) [d,d,d,d,d,e,e,e,e] := by
    rcases orientSide low h n t u x tu xt xu with ar|ar
    · exact directedSide low h n u x tu xt xu ar
    rw [union_comm T U]
    exact directedSide low h n t x tu.symm xu xt ar
  exact ⟨fun i => (h.rule _ _).1 _ _ sub (y.1 i),y.2.up (union_subset_union sub (Subset.refl _))⟩

theorem pairOrQuartet (low : ThinSide W a d e) (h : Counter W C R) (n : Roles a b c d e)
    (w : P W G [b,b,c,c]) (off : Disjoint S G) (hit : R d i S)
    (few : ¬ P W G [a,a]) : P W (G ∪ S) [a,a,a,a] := by
  have no2 : ¬ P W (univ \ (univ \ G)) (List.replicate 2 a) := by
    intro z
    exact few (z.up (by simp))
  by_contra no
  have no4 : ¬ P W (univ \ (univ \ (G ∪ S))) (List.replicate 4 a) := by
    intro z
    exact no (z.up (by simp))
  obtain ⟨K,hk,f,_⟩ := hits (m := 4) h a _ rfl no2
  obtain ⟨L,hl,_,u⟩ := hits (m := 2) h a _ rfl no4
  have lc : 2 ≤ (K \ L).card := by
    have := le_card_sdiff L K
    omega
  have v : P W ((univ \ G) \ L.biUnion (C a)) (List.replicate 2 a) := by
    apply reps.mpr
    apply pick (fun k => C a k ∩ (univ \ G)) lc
      (fun _ _ z => Disjoint.mono inter_subset_left inter_subset_left (h.hd a z))
    · exact fun k kh => h.loc (f k (mem_sdiff.mp kh).1)
    intro k kh
    refine subset_sdiff.mpr ⟨inter_subset_right,disjoint_left.mpr ?_⟩
    intro z hz zy
    obtain ⟨j,hj,hzj⟩ := mem_biUnion.mp zy
    exact disjoint_left.mp (h.hd a (show k ≠ j from fun eq => (mem_sdiff.mp kh).2 (eq ▸ hj)))
      (mem_inter.mp hz).1 hzj
  have sep : Disjoint (L.biUnion (C a) ∩ (univ \ (G ∪ S))) (G ∪ S) :=
    sdiff_disjoint.mono_left inter_subset_right
  have active := (sideEffect low h n (u.join w (sep.mono_right subset_union_left)) v
    (disjoint_union_right.mpr ⟨sdiff_disjoint.mono_right inter_subset_left,
      sdiff_disjoint.mono_left sdiff_subset⟩)).1 i
  have away := disjoint_union_right.mpr ⟨(sep.mono_right subset_union_right).symm,off⟩
  exact MmsOrientation.intersect (h.rule d i) hit active
    (fun _ _ x y => disjoint_left.mp away x y)


theorem lift441 (low : ThinSide W b a c) (h : Counter W C R) (n : Roles a b c d e)
    (p : Square W d e G) (w : P W S [a]) (hit : R a i S) (off : Disjoint G S) :
    P W (G ∪ S) [a,a,a,a,a,c,c,c,c] := by
  have perm : ([3,3,3,3,4,4,4,4] : List I).Perm [3,3,4,4,3,3,4,4] := by decide
  have v : P W G ([d,d,e,e] ++ [d,d,e,e]) := P.shuffle p (perm.map ![a,b,c,d,e])
  obtain ⟨T,U,sub,tu,t,u⟩ := v.pieces
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n₁ : Roles d e b a c :=
    ⟨de,bd.symm,ad.symm,cd.symm,be.symm,ae.symm,ce.symm,ab.symm,bc,ac⟩
  have n₂ : Roles d e b c a := turnRoles n₁
  have n₃ : Roles b d e a c :=
    ⟨bd,be,ab.symm,bc,de,ad.symm,cd.symm,ae.symm,ce.symm,ac⟩
  by_cases two : P W U [b,b]
  · have s := ((t.join two tu).up sub).join w off
    have p₁ : ([3,3,4,4,1,1,0] : List I).Perm [3,4,1,0,3,4,1] := by decide
    have p₂ : ([2,2,2,2,2,3,4,1] : List I).Perm [3,4,1,2,2,2,2,2] := by decide
    have z := replaceFour (L := [d,e,b]) h n₁ (s.shuffle (p₁.map ![a,b,c,d,e]))
    exact replaceFour (L := [c,c,c,c]) h n₂ (z.shuffle (p₂.map ![a,b,c,d,e]))
  have q : P W (U ∪ S) ([b,b] ++ [b,b]) :=
    pairOrQuartet low h n₃ u (off.symm.mono_right (subset_union_right.trans sub)) hit two
  obtain ⟨X,Y,xy,sep,x,y⟩ := q.pieces
  have away := disjoint_union_right.mpr ⟨tu,off.mono_left (subset_union_left.trans sub)⟩
  have xt := (away.mono_right (subset_union_left.trans xy)).symm
  have yt := (away.mono_right (subset_union_right.trans xy)).symm
  have z := (sideEffect low h n₃ (x.join t xt) y (disjoint_union_right.mpr ⟨sep.symm,yt⟩)).2
  apply z.up
  have inc : X ∪ Y ⊆ G ∪ S :=
    xy.trans (union_subset_union (subset_union_right.trans sub) (Subset.refl _))
  exact union_subset (union_subset (subset_union_left.trans inc)
    ((subset_union_left.trans sub).trans subset_union_left)) (subset_union_right.trans inc)

end
end MmsSpares

open MmsNext MmsGuard MmsCube MmsSpares

theorem mms_square_with_spare_to_nine {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (G S : Finset α) (a b c d e : Fin 5)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (p : mms_pack_slots W ∅ G ([d,d,d,d,e,e,e,e].map fun t => (t,false)))
    (off : Disjoint G S) (i : Fin 5) (hit : R a i S) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun t => (t,false)) ∨
    mms_pack_slots W ∅ Finset.univ ([a,a,a,a,c,c,c,b,b].map fun t => (t,false)) ∨
    mms_pack_slots W ∅ Finset.univ ([c,c,c,c,a,a,a,b,b].map fun t => (t,false)) ∨
    mms_pack_slots W ∅ (G ∪ S) ([a,a,a,a,a,c,c,c,c].map fun t => (t,false)) := by
  by_cases w : P W Finset.univ [0,1,2,3,4]
  · exact .inl w
  have h : Counter W C R := ⟨hd,hr,ok,w⟩
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  by_cases y : P W Finset.univ [a,a,a,a,c,c,c,b,b]
  · exact .inr (.inl y)
  by_cases z : P W Finset.univ [c,c,c,c,a,a,a,b,b]
  · exact .inr (.inr (.inl z))
  have low : ThinSide W b a c := ⟨fun _ r => y (r.up (Finset.subset_univ _)),
    fun _ r => z (r.up (Finset.subset_univ _))⟩
  have a1 : P W S [a] := (one (h.loc hit)).up Finset.inter_subset_right
  exact .inr (.inr (.inr (lift441 (G := G) low h n p a1 hit off)))
