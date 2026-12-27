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

/-!
# mms_four_four_two_rainbow

Topic: fair_division   Node: 98932065a00f

Provenance: helper lemma. OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. Further steps in the disjoint-pairs condition. See state/campaigns/subadditive_half_mms_five/two_pairs.md and square.md, experiments 83187, 83200, 83211 and 83261.

On a finite set each of five rows has five internally disjoint classes, each equipped with a monotone self-dual rule. Wins are arbitrary except that any accepted subset of a class must win for its row. Suppose three distinct rows admit mutually disjoint wins with multiplicities 4,4,2 or 5,3,2 in a pool G. Then the full set admits disjoint wins for all five rows.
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

def Spare (W : I → Finset α → Prop) (d e : I) (X : Finset α) :=
  ∀ S, Disjoint X S → ¬ P W S [d,d,d,d,e,e,e,e]

theorem mixed (h : Counter W C R) (n : Roles a b c d e) (w : P W X [a,b]) :
    Spare W d e X := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have r : Roles d e a b c :=
    ⟨de,ad.symm,bd.symm,cd.symm,ae.symm,be.symm,ce.symm,ab,ac,bc⟩
  intro S sx p
  exact MmsCube.impossible h ⟨d,e,a,b,c,r,p.join w sx.symm⟩

theorem allBut (h : Counter W C R) (i : I)
    (win : ∀ k, k ≠ i → R d k S) : P W (S \ C d i) [d,d,d,d] := by
  apply (reps (n := 4)).mpr
  apply pick (fun k => C d k ∩ S) (show 4 ≤ (univ.erase i).card by simp [I])
    (fun _ _ z => Disjoint.mono inter_subset_left inter_subset_left (h.hd d z))
    (fun k hk => h.loc (win k (mem_erase.mp hk).1))
  exact fun _ hk => subset_sdiff.mpr
    ⟨inter_subset_right,Disjoint.mono_left inter_subset_left (h.hd d (mem_erase.mp hk).1)⟩

theorem push (h : Counter W C R) (n : Roles a b c d e)
    (q : P W U [a,b,c]) (sp : Spare W d e X)
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (wins : ∀ l, l ≠ i → Arrow C R d e T U l j) :
    ∃ k, k ≠ j ∧ Arrow C R d e U X i k := by
  by_contra! no
  have dp := allBut (S := T ∪ (U ∩ C e j)) h i wins
  have ep := allBut h j (fun k ne => initial h n q i k (no k ne))
  have off : Disjoint ((T ∪ (U ∩ C e j)) \ C d i) ((U ∪ (C d i \ X)) \ C e j) := by
    apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨uz,nd⟩ := mem_sdiff.mp hz
    obtain ⟨vz,ne⟩ := mem_sdiff.mp hy
    exact disjoint_left.mp tu
      ((mem_union.mp uz).resolve_right (fun g => ne (mem_inter.mp g).2))
      ((mem_union.mp vz).resolve_right (fun g => nd (mem_sdiff.mp g).1))
  exact sp _ (disjoint_union_right.mpr
    ⟨(disjoint_union_right.mpr ⟨xt,xu.mono_right inter_subset_left⟩).mono_right sdiff_subset,
      (disjoint_union_right.mpr ⟨xu,disjoint_sdiff⟩).mono_right sdiff_subset⟩) (dp.join ep off)

theorem noFull (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (sp : Spare W d e X) (sq : Spare W d e Y)
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (yt : Disjoint Y T) (yu : Disjoint Y U) (xy : Disjoint X Y)
    (wins : ∀ i, Arrow C R d e T U i j) : False := by
  have go (i) := push (i := i) h n q sp tu xt xu (fun l _ => wins l)
  have full (i) : R d i (U ∪ X) := by
    obtain ⟨k,_,w⟩ := go i
    exact (h.rule _ _).1 _ _ (union_subset_union (Subset.refl _) inter_subset_left) w
  obtain ⟨k,_,w⟩ := go 0
  have dp := allBut h 0 (fun i _ => full i)
  have ep := allBut h k (fun _ ne => step h n p tu xt.symm w ne)
  have off : Disjoint ((U ∪ X) \ C d 0) ((T ∪ (U ∩ C d 0)) \ C e k) := by
    apply Disjoint.mono_right sdiff_subset
    apply disjoint_union_right.mpr
    exact ⟨(disjoint_union_left.mpr ⟨tu.symm,xt⟩).mono_left sdiff_subset,
      sdiff_disjoint.mono_right inter_subset_right⟩
  exact sq _ (disjoint_union_right.mpr
    ⟨(disjoint_union_right.mpr ⟨yu,xy.symm⟩).mono_right sdiff_subset,
      (disjoint_union_right.mpr ⟨yt,yu.mono_right inter_subset_left⟩).mono_right sdiff_subset⟩)
    (dp.join ep off)

theorem reverseAll (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (tu : Disjoint T U)
    (no : ¬ Arrow C R d e T U i j) (l : I) (li : l ≠ i) : Arrow C R d e U T l j := by
  by_contra w
  apply MmsOrientation.intersect (h.rule e j) (initial h n p i j no) (initial h n q l j w)
  intro z _ x y
  rcases mem_union.mp x with x|x <;> rcases mem_union.mp y with y|y
  · exact disjoint_left.mp tu x y
  · exact (mem_sdiff.mp y).2 x
  · exact (mem_sdiff.mp x).2 y
  · exact disjoint_left.mp (h.hd d li.symm) (mem_sdiff.mp x).1 (mem_sdiff.mp y).1

theorem twoSpares (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (sp : Spare W d e X) (sq : Spare W d e Y)
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (yt : Disjoint Y T) (yu : Disjoint Y U) (xy : Disjoint X Y) : False := by
  have nix : ¬ ∀ i, Arrow C R d e T U i 0 := noFull h n p q sp sq tu xt xu yt yu xy
  have niy : ¬ ∀ i, Arrow C R d e U T i 0 := noFull h n q p sp sq tu.symm xu xt yu yt xy
  obtain ⟨i,ix⟩ := not_forall.mp nix
  obtain ⟨l,ly⟩ := not_forall.mp niy
  have eq : l = i := Classical.byContradiction fun li => ly (reverseAll h n p q tu ix l li)
  subst l
  obtain ⟨j,_,x⟩ := push h n p sp tu.symm xu xt (reverseAll h n p q tu ix)
  obtain ⟨k,_,y⟩ := push h n q sq tu yt yu (reverseAll h n q p tu.symm ly)
  apply MmsOrientation.intersect (h.rule d i) x y
  intro z _ hx hy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact disjoint_left.mp tu hx hy
  · exact disjoint_left.mp yt (mem_inter.mp hy).1 hx
  · exact disjoint_left.mp xu (mem_inter.mp hx).1 hy
  · exact disjoint_left.mp xy (mem_inter.mp hx).1 (mem_inter.mp hy).1

theorem groups (h : Counter W C R) (n : Roles a b c d e)
    (p : P W G ([a,b,c] ++ ([a,b,c] ++ ([a,b] ++ [i,j]))))
    (endpair : ∀ X, P W X [i,j] → Spare W d e X) : False := by
  obtain ⟨T,M,_,tm,t,m⟩ := p.pieces
  obtain ⟨U,L,ul,off,u,l⟩ := m.pieces
  obtain ⟨X,Y,sub,xy,x,y⟩ := l.pieces
  have ut := tm.symm.mono_left (subset_union_left.trans ul)
  have lt := tm.symm.mono_left (subset_union_right.trans ul)
  have xs := subset_union_left.trans sub
  have ys := subset_union_right.trans sub
  exact twoSpares h n t u (mixed h n x) (endpair Y y)
    ut.symm (lt.mono_left xs) (off.symm.mono_left xs)
    (lt.mono_left ys) (off.symm.mono_left ys) xy

theorem no442 (h : Counter W C R) (n : Roles a b c d e)
    (p : P W G [a,a,a,a,b,b,b,b,c,c]) : False := by
  have perm : ([0,0,0,0,1,1,1,1,2,2] : List I).Perm [0,1,2,0,1,2,0,1,0,1] := by decide
  exact groups (i := a) (j := b) h n (p.shuffle (perm.map ![a,b,c,d,e])) (fun _ => mixed h n)

theorem no532 (h : Counter W C R) (n : Roles a b c d e)
    (p : P W G [a,a,a,a,a,b,b,b,c,c]) : False := by
  have perm : ([0,0,0,0,0,1,1,1,2,2] : List I).Perm [0,1,2,0,1,2,0,1,0,0] := by decide
  apply groups (i := a) (j := a) h n (p.shuffle (perm.map ![a,b,c,d,e]))
  intro X x S xs p
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have r : Roles d e a b c :=
    ⟨de,ad.symm,bd.symm,cd.symm,ae.symm,be.symm,ce.symm,ab,ac,bc⟩
  exact no442 h r (p.join x xs.symm)

end
end MmsSpares

open MmsNext MmsGuard MmsCube MmsSpares

theorem mms_four_four_two_rainbow {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (G : Finset α) (a b c : Fin 5) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : ∃ L ∈ ([[a,a,a,a,b,b,b,b,c,c],[a,a,a,a,a,b,b,b,c,c]] : List (List (Fin 5))),
      mms_pack_slots W ∅ G (L.map fun x => (x,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)) := by
  by_contra no
  have h : Counter W C R := ⟨hd,hr,ok,no⟩
  obtain ⟨d,ad,bd,cd⟩ := (show ∀ a b c : I, ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d by decide) a b c
  obtain ⟨e,_,ae,be,ce,de⟩ := missing ab ac ad bc bd cd
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  obtain ⟨L,l,w⟩ := p
  simp only [List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl|rfl
  · exact MmsSpares.no442 h n w
  exact MmsSpares.no532 h n w
