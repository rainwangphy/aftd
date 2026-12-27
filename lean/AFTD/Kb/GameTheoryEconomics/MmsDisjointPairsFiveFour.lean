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
import AFTD.Kb.GameTheoryEconomics.MmsOneSpareFiveFour
import AFTD.Kb.GameTheoryEconomics.MmsTightFiveFourOne

/-!
# mms_disjoint_pairs_five_four

Topic: fair_division   Node: a233f1f198b4

Provenance: helper lemma. OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. Further steps in the disjoint-pairs condition. See state/campaigns/subadditive_half_mms_five/two_pairs.md and square.md, experiments 83187, 83200, 83211 and 83261.

On a finite set each of five rows has five internally disjoint classes, each equipped with a monotone self-dual rule. Wins are arbitrary except that any accepted subset of a class must win for its row. Suppose a,b,c,d,e are distinct and some pool G supports four wins each of a,b, all eight mutually disjoint. Then the full set supports one win per row disjointly or one of the two pairs a,b and d,e admits disjoint packings in both orders five and four and four and five, possibly in different allocations.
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

def Square (W : I → Finset α → Prop) (d e : I) (G : Finset α) :=
  P W G [d,d,d,d,e,e,e,e]

theorem ofLeads (r : Leads W d e) : Square W d e univ := by
  have perm : ([0,0,0,0,0,1,1,1,1] : List I).Perm [0,0,0,0,1,1,1,1,0] := by decide
  have x : P W univ ([d,d,d,d,e,e,e,e] ++ [d]) := P.shuffle r (perm.map ![d,e,d,e,d])
  obtain ⟨T,U,_,_,t,_⟩ := x.pieces
  exact t.up (subset_univ _)

theorem convert222 (h : Counter W C R) (n : Roles a b c d e)
    (bad : ¬ Leads W d e) (p : P W G [a,a,b,b,c,c]) : Square W d e G := by
  have perm : ([0,0,1,1,2,2] : List I).Perm [0,1,2,0,1,2] := by decide
  have x : P W G ([a,b,c] ++ [a,b,c]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,U,sub,off,t,u⟩ := x.pieces
  exact (inside h n t u bad off).up sub

theorem squareOf222 (h : Counter W C R) (n : Roles a b c d e)
    (p : P W univ [a,a,b,b,c,c]) : Square W d e univ := by
  by_cases r : Leads W d e
  · exact ofLeads r
  exact convert222 h n r p

theorem lowerCut (h : Counter W C R) (n : Roles a b c d e) (bad : ¬ Leads W d e)
    (mn : ∀ H ⊆ G, Square W d e H → G ⊆ H)
    (x : P W X [a,a]) (y : P W Y [b,b]) (xy : Disjoint X Y)
    (s : P W S [a,a,b,b]) (off : Disjoint (X ∪ Y) S) (inc : (X ∪ Y) ∪ S ⊆ G) :
    1 ≤ (touch (C c) X).card ∧ (touch (C c) (X ∪ Y)).card ≤ 2 := by
  have no4 : ¬ P W (univ \ (X ∪ Y)) (List.replicate 4 c) := by
    intro w
    obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
    exact bad (pair422 h ⟨ac.symm,bc.symm,cd,ce,ab,ad,ae,bd,be,de⟩
      (w.join (x.join y xy) sdiff_disjoint))
  obtain ⟨L,size,win,r⟩ := hits (m := 2) h c _ rfl no4
  constructor
  · by_contra! few
    have low : touch (C c) X = ∅ := card_eq_zero.mp (by omega)
    have two : P W Y [c,c] := by
      apply P.up r
      intro z hz
      obtain ⟨zl,g⟩ := mem_inter.mp hz
      obtain ⟨i,_,zz⟩ := mem_biUnion.mp zl
      exact (mem_union.mp g).resolve_left fun xx =>
        notMem_empty i (low ▸ (touched.mpr (not_disjoint_iff.mpr ⟨z,zz,xx⟩)))
    have w := x.join two xy
    have perm : ([0,0,2,2,0,0,1,1] : List I).Perm [0,0,0,0,1,1,2,2] := by decide
    exact bad (pair422 h n ((w.join s off).shuffle (perm.map ![a,b,c,d,e])))
  have weak : Disjoint (L.biUnion (C c) ∩ (X ∪ Y)) S := off.mono_left inter_subset_right
  have back := mn _ ((union_subset_union inter_subset_right (Subset.refl _)).trans inc)
    (convert222 h n bad ((s.join r weak.symm).up (by rw [union_comm])))
  have cov : X ∪ Y ⊆ L.biUnion (C c) := by
    intro z hz
    exact (mem_inter.mp ((mem_union.mp (back (inc (mem_union_left _ hz)))).resolve_right
      (disjoint_left.mp off hz))).1
  exact (card_le_card (thin (h.hd c) cov)).trans size.le


theorem reduce (h : Counter W C R) (n : Roles a b c d e)
    (bad : ¬ Leads W d e) (p : Square W a b G) :
    ∃ H ⊆ G, Square W d e H ∧ ¬ G ⊆ H := by
  by_contra! mn
  have raw : P W G ([a,a] ++ ([a,a] ++ List.replicate 4 b)) := p
  obtain ⟨X,Y,sub,xy,x,y⟩ := raw.pieces
  obtain ⟨Z,B,zb,sep,z,bp⟩ := y.pieces
  obtain ⟨f,w,s,fd⟩ := reps.mp bp
  have inc : univ.biUnion f ⊆ B := biUnion_subset.mpr fun t _ => s t
  have bs := subset_union_right.trans zb
  have zs := subset_union_left.trans zb
  have side (L : Finset (Fin 4)) (l : L.card = 2) :
      1 ≤ (touch (C c) X).card ∧ (touch (C c) (L.biUnion f ∪ X)).card ≤ 2 := by
    obtain ⟨J,r,off,lp,rp⟩ := MmsRotate.splitTwo (m := 2) w fd L l rfl
    have lb := subset_union_left.trans (r.trans inc)
    have jb := subset_union_right.trans (r.trans inc)
    have ly := lb.trans bs
    have jy := jb.trans bs
    have order : P W (Z ∪ J) [a,a,b,b] := z.join rp (sep.mono_right jb)
    rw [union_comm (L.biUnion f) X]
    apply lowerCut h n bad mn x lp (xy.mono_right ly) order
    · exact disjoint_union_left.mpr ⟨xy.mono_right (union_subset zs jy),
        disjoint_union_right.mpr ⟨sep.symm.mono_left lb,off⟩⟩
    exact (union_subset (union_subset_union (Subset.refl _) ly)
      ((union_subset zs jy).trans subset_union_right)).trans sub
  obtain ⟨L,_,l⟩ := exists_subset_card_eq
    (show 2 ≤ (univ : Finset (Fin 4)).card by simp)
  have few := gatherTwoSlots 1 (by decide : 2 ≤ 4) (C c) (univ.biUnion f ∪ X) X f
    (Subset.refl _) (side L l).1 (fun L l => (side L l).2)
  have outside : P W (univ \ (univ.biUnion f ∪ X)) (List.replicate 3 c) := by
    by_contra nt
    obtain ⟨J,len,win,_⟩ := hits (m := 3) h c _ rfl nt
    have ct : J ⊆ touch (C c) (univ.biUnion f ∪ X) := by
      intro i hi
      apply touched.mpr
      intro di
      exact ((h.rule _ _).2 _ |>.mp (win i hi))
        ((h.rule c i).1 _ _ (subset_sdiff.mpr ⟨inter_subset_left,di.mono_left inter_subset_left⟩)
          ((mms_self_dual_local (h.rule c i) _).mpr (win i hi)))
    have count := (card_le_card ct).trans few
    omega
  have three : P W (univ.biUnion f) (List.replicate 3 b) :=
    reps.mpr (subfamily w fd (by simp))
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles c b a d e :=
    ⟨bc.symm,ac.symm,cd,ce,ab.symm,bd,be,ad,ae,de⟩
  exact bad (pair332 h n' (outside.join (three.join x (xy.symm.mono_left (inc.trans bs)))
    sdiff_disjoint))

theorem disjointPairs (h : Counter W C R) (n : Roles a b c d e)
    (p : Square W a b G) : Leads W a b ∨ Leads W d e := by
  by_contra! no
  let test := fun S => Square W a b S ∨ Square W d e S
  obtain ⟨M,mg,lo⟩ := exists_min_image ((univ : Finset (Finset α)).filter test) Finset.card
    ⟨G,mem_filter.mpr ⟨mem_univ _,.inl p⟩⟩
  have mn : ∀ H ⊆ M, test H → M ⊆ H := fun H sub hh =>
    (eq_of_subset_of_card_le sub (lo H (mem_filter.mpr ⟨mem_univ _,hh⟩))).symm.subset
  rcases (mem_filter.mp mg).2 with u|u
  · obtain ⟨H,s,w,k⟩ := reduce h n no.2 u
    exact k (mn H s (.inr w))
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles d e c a b :=
    ⟨de,cd.symm,ad.symm,bd.symm,ce.symm,ae.symm,be.symm,ac.symm,bc.symm,ab⟩
  obtain ⟨H,s,w,k⟩ := reduce h n' no.1 u
  exact k (mn H s (.inl w))

omit [Fintype α] in
theorem reverseSquare (p : Square W a b G) : Square W b a G := by
  have perm : ([1,1,1,1,0,0,0,0] : List I).Perm [0,0,0,0,1,1,1,1] := by decide
  exact P.shuffle p (perm.map ![b,a,b,a,b])

theorem bothPairs (h : Counter W C R) (n : Roles a b c d e)
    (p : Square W a b G) :
    (Leads W a b ∧ Leads W b a) ∨ (Leads W d e ∧ Leads W e d) := by
  have f := disjointPairs h n p
  have g := disjointPairs h (turnRoles n) p
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have r : Roles b a c d e := ⟨ab.symm,bc,bd,be,ac,ad,ae,cd,ce,de⟩
  have x := disjointPairs h r (reverseSquare p)
  have y := disjointPairs h (turnRoles r) (reverseSquare p)
  tauto


end
end MmsSpares

open MmsNext MmsGuard MmsCube MmsSpares

theorem mms_disjoint_pairs_five_four {α : Type} [DecidableEq α] [Fintype α]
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
    ((mms_pack_slots W ∅ Finset.univ ([a,a,a,a,a,b,b,b,b].map fun x => (x,false)) ∧
      mms_pack_slots W ∅ Finset.univ ([b,b,b,b,b,a,a,a,a].map fun x => (x,false))) ∨
     (mms_pack_slots W ∅ Finset.univ ([d,d,d,d,d,e,e,e,e].map fun x => (x,false)) ∧
      mms_pack_slots W ∅ Finset.univ ([e,e,e,e,e,d,d,d,d].map fun x => (x,false)))) := by
  by_cases w : P W Finset.univ [0,1,2,3,4]
  · exact .inl w
  have h : Counter W C R := ⟨hd,hr,ok,w⟩
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  exact .inr (bothPairs (G := G) h n p)
