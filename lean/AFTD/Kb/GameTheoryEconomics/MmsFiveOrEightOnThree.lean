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

/-!
# mms_five_or_eight_on_three

Topic: fair_division   Node: 921a4fc155a4

Provenance: helper lemma. Toward subadditive_half_mms_five. OP-4106, IN-3060. See state/campaigns/subadditive_half_mms_five/guarded.md. Compare arXiv:2502.05141, arXiv:2612.31277 §4, the six-bundle result 2026-12-23-op-4106-2, the 331 result 2026-12-27-op-4106-2 and subadditive_half_mms_five_or_three_doubles.

On a finite set each of five rows has five internally disjoint classes with monotone self-dual rules. Every accepted subset of a class wins for the row. Either all five rows have disjoint wins, or there are eight disjoint wins on three distinct rows with counts 422 or 332.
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

theorem crossColumn (h : Counter W C R) (tu : Disjoint T U) (sub : T ∪ U ⊆ G)
    (x : ∀ l, l ≠ i → Arrow C R d e T (U ∪ S) l j)
    (y : ∀ r, r ≠ j → Arrow C R e d U T r i) :
    Square W d e (G ∪ (S ∩ C e j)) := by
  have dp := allBut (S := T ∪ ((U ∪ S) ∩ C e j)) h i x
  have ep := allBut (S := U ∪ (T ∩ C d i)) h j y
  have off : Disjoint ((T ∪ ((U ∪ S) ∩ C e j)) \ C d i) ((U ∪ (T ∩ C d i)) \ C e j) := by
    apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨uz,nd⟩ := mem_sdiff.mp hz
    obtain ⟨vz,ne⟩ := mem_sdiff.mp hy
    exact disjoint_left.mp tu
      ((mem_union.mp uz).resolve_right (fun g => ne (mem_inter.mp g).2))
      ((mem_union.mp vz).resolve_right (fun g => nd (mem_inter.mp g).2))
  apply (dp.join ep off).up
  refine union_subset (sdiff_subset.trans ?_) (sdiff_subset.trans
    ((union_subset (subset_union_right.trans sub) (inter_subset_left.trans
      (subset_union_left.trans sub))).trans subset_union_left))
  refine union_subset ((subset_union_left.trans sub).trans subset_union_left) ?_
  intro z hz
  obtain ⟨us,zj⟩ := mem_inter.mp hz
  rcases mem_union.mp us with u|s
  · exact mem_union_left _ (sub (mem_union_right _ u))
  exact mem_union_right _ (mem_inter.mpr ⟨s,zj⟩)

theorem plainColumn (h : Counter W C R) (tu : Disjoint T U) (sub : T ∪ U ⊆ G)
    (x : ∀ l, l ≠ i → Arrow C R d e T U l j)
    (y : ∀ r, r ≠ j → Arrow C R e d U T r i) : Square W d e G := by
  have x' : ∀ l, l ≠ i → Arrow C R d e T (U ∪ ∅) l j := by simpa using x
  simpa using crossColumn h tu sub x' y

theorem guardedFive (h : Counter W C R) (low : Low W) (n : Roles a b c d e)
    (tu : Disjoint T U) (ts : Disjoint T S) (us : Disjoint U S) (w : W c S)
    (i : I) (f g : I → I)
    (x : ∀ l, l ≠ i → R d l (U ∪ (C e (f l) \ (T ∪ S))))
    (y : ∀ r, R e r (T ∪ (U ∩ C d i) ∪ (C d (g r) \ (U ∪ S))))
    (avoid : ∀ l, l ≠ i → g (f l) ≠ l) : False := by
  let D l := C d l ∩ (U ∪ (C e (f l) \ (T ∪ S)))
  let E r := C e r ∩ (T ∪ (U ∩ C d i) ∪ (C d (g r) \ (U ∪ S)))
  let L := univ.erase i
  have dp : P W (L.biUnion D) (List.replicate 4 d) := by
    apply reps.mpr
    apply pick D (show 4 ≤ L.card by simp [L,I])
      (fun _ _ z => Disjoint.mono inter_subset_left inter_subset_left (h.hd d z))
      (fun l hl => h.loc (x l (mem_erase.mp hl).1))
    exact fun _ hl => subset_biUnion_of_mem _ hl
  have ep : P W (univ.biUnion E) (List.replicate 5 e) :=
    reps.mpr ⟨E,fun r => h.loc (y r),fun r => subset_biUnion_of_mem _ (mem_univ r),
      fun _ _ ne => Disjoint.mono inter_subset_left inter_subset_left (h.hd e ne)⟩
  have off : Disjoint (L.biUnion D) (univ.biUnion E) := by
    apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨l,hl,dl⟩ := mem_biUnion.mp hz
    obtain ⟨r,_,er⟩ := mem_biUnion.mp hy
    obtain ⟨di,dx⟩ := mem_inter.mp dl
    obtain ⟨ej,ey⟩ := mem_inter.mp er
    have skip : z ∉ U ∩ C d i := fun a =>
      disjoint_left.mp (h.hd d (mem_erase.mp hl).1) di (mem_inter.mp a).2
    have ev : z ∈ T ∪ (C d (g r) \ (U ∪ S)) := by
      rcases mem_union.mp ey with t|t
      · exact mem_union_left _ ((mem_union.mp t).resolve_right skip)
      exact mem_union_right _ t
    rcases mem_union.mp dx with v|v <;> rcases mem_union.mp ev with t|t
    · exact disjoint_left.mp tu t v
    · exact (mem_sdiff.mp t).2 (mem_union_left _ v)
    · exact (mem_sdiff.mp v).2 (mem_union_left _ t)
    · have eq : r = f l := Classical.byContradiction fun ne =>
        disjoint_left.mp (h.hd e ne) ej (mem_sdiff.mp v).1
      subst r
      exact disjoint_left.mp (h.hd d (avoid l (mem_erase.mp hl).1)) (mem_sdiff.mp t).1 di
  have ds : Disjoint (L.biUnion D) S := by
    apply disjoint_left.mpr
    intro z hz zs
    obtain ⟨l,_,dl⟩ := mem_biUnion.mp hz
    exact (mem_sdiff.mp ((mem_union.mp (mem_inter.mp dl).2).resolve_left
      (fun u => disjoint_left.mp us u zs))).2 (mem_union_right _ zs)
  have es : Disjoint (univ.biUnion E) S := by
    apply disjoint_left.mpr
    intro z hz zs
    obtain ⟨r,_,er⟩ := mem_biUnion.mp hz
    have rs : Disjoint (T ∪ (U ∩ C d i)) S :=
      disjoint_union_left.mpr ⟨ts,us.mono_left inter_subset_left⟩
    exact (mem_sdiff.mp ((mem_union.mp (mem_inter.mp er).2).resolve_left
      (fun t => disjoint_left.mp rs t zs))).2 (mem_union_right _ zs)
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles e d c a b :=
    ⟨de.symm,ce.symm,ae.symm,be.symm,cd.symm,ad.symm,bd.symm,ac.symm,bc.symm,ab⟩
  exact low _ ⟨e,d,c,a,b,n',(ep.join dp off.symm).join (one w)
    (disjoint_union_left.mpr ⟨es,ds⟩)⟩

theorem guardedColumn (h : Counter W C R) (low : Low W) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (tu : Disjoint T U)
    (w : W c S) (gs : Disjoint G S) (sub : T ∪ U ⊆ G)
    (full : Full C R d e T U) (i : I) :
    ∃ l, l ≠ i ∧ Square W d e (G ∪ (S ∩ C d l)) := by
  obtain ⟨j,col⟩ := full
  have ut : U ∪ T ⊆ G := (union_comm U T).subset.trans sub
  by_contra! no
  have ns : ¬ Square W d e G := by
    obtain ⟨l,ne⟩ := exists_ne i
    exact fun sq => no l ne (P.up sq subset_union_left)
  have bad (l : I) : ∃ r, l ≠ i → ¬ Arrow C R e d U (T ∪ S) r l := by
    by_cases li : l = i
    · exact ⟨0,fun x => (x li).elim⟩
    by_contra bad
    have good (r : I) : Arrow C R e d U (T ∪ S) r l := by
      by_contra neg
      exact bad ⟨r,fun _ => neg⟩
    exact no l li (reverseSquare (crossColumn h tu.symm ut
      (i := j) (j := l) (fun r _ => good r) (fun m _ => col m)))
  choose f hf using bad
  have other (r : I) : ∃ m, ¬ Arrow C R e d T U r i → ¬ Arrow C R d e T (U ∪ S) m r := by
    by_cases pos : Arrow C R e d T U r i
    · exact ⟨i,fun neg => (neg pos).elim⟩
    have rev := reverseAll h (turnRoles n) p q tu pos
    have back : ¬ Arrow C R e d U T r i := by
      intro ar
      have all (v : I) : Arrow C R e d U T v i := by
        by_cases vr : v = r
        · exact vr.symm ▸ ar
        exact rev v vr
      exact ns (plainColumn h tu sub (i := i) (j := j) (fun v _ => col v) (fun v _ => all v))
    have forward := reverseAll h (turnRoles n) q p tu.symm back
    have ex : ∃ m, m ≠ i ∧ ¬ Arrow C R d e U T m r := by
      by_contra! yes
      exact ns (reverseSquare (plainColumn h tu sub forward yes))
    obtain ⟨m,mi,mx⟩ := ex
    have ahead := reverseAll h n q p tu.symm mx
    refine ⟨m,fun _ ar => no m mi ?_⟩
    have dx (l : I) (_li : l ≠ i) : Arrow C R d e T (U ∪ (S ∩ C d m)) l r := by
      by_cases lm : l = m
      · subst l
        apply (h.rule d m).1 _ _ _ ((mms_self_dual_local (h.rule d m) _).mpr ar)
        intro z hz
        obtain ⟨dm,dz⟩ := mem_inter.mp hz
        rcases mem_union.mp dz with t|v
        · exact mem_union_left _ t
        obtain ⟨v,er⟩ := mem_inter.mp v
        exact mem_union_right _ (mem_inter.mpr ⟨(mem_union.mp v).elim
          (mem_union_left _) (fun s => mem_union_right _ (mem_inter.mpr ⟨s,dm⟩)),er⟩)
      exact (h.rule d l).1 _ _ (union_subset_union (Subset.refl _)
        (inter_subset_inter subset_union_left (Subset.refl _))) (ahead l lm)
    exact P.up (crossColumn h tu sub dx rev) (union_subset_union (Subset.refl _) inter_subset_left)
  choose g hg using other
  let g' := fun r => if Arrow C R e d T U r i then i else g r
  apply guardedFive h low n tu (gs.mono_left (subset_union_left.trans sub))
    (gs.mono_left (subset_union_right.trans sub)) w i f g'
  · exact fun l li => initial h (turnRoles n) q _ _ (hf l li)
  · intro r
    by_cases z : Arrow C R e d T U r i
    · exact (h.rule _ _).1 _ _ subset_union_left z
    have z' := initial h n p _ _ (hg r z)
    have eq : g' r = g r := if_neg z
    rw [eq]
    exact (h.rule _ _).1 _ _ (union_subset_union subset_union_left (Subset.refl _)) z'
  intro l li eq
  by_cases t : Arrow C R e d T U (f l) i
  · have r : g' (f l) = i := if_pos t
    exact li (eq.symm.trans r)
  have gl : g (f l) = l := (show g' (f l) = g (f l) from if_neg t).symm.trans eq
  have a1 : ¬ Arrow C R e d U T (f l) l :=
    fun u => hf l li ((h.rule _ _).1 _ _ (union_subset_union (Subset.refl _)
      (inter_subset_inter subset_union_left (Subset.refl _))) u)
  have hm := hg (f l) t
  rw [gl] at hm
  have a2 : ¬ Arrow C R d e T U l (f l) :=
    fun u => hm ((h.rule _ _).1 _ _ (union_subset_union (Subset.refl _)
      (inter_subset_inter subset_union_left (Subset.refl _))) u)
  exact ns (reverseSquare (plainColumn h tu sub
    (reverseAll h (turnRoles n) q p tu.symm a1) (reverseAll h n p q tu a2)))

theorem extraAtTriple (h : Counter W C R) (low : Low W) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (w : W c S) (ts : Disjoint T S) :
    ∃ i, R d i (T ∪ S) := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles c a b e d :=
    ⟨ac.symm,bc.symm,ce,cd,ab,ae,ad,be,bd,de.symm⟩
  have perm : ([0,1,2] : List I).Perm [2,0,1] := by decide
  exact oneHit low h n' (p.shuffle (perm.map ![a,b,c,d,e])) (one w) ts
theorem flexWide (h : Counter W C R) (nf : Low W) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (tu : Disjoint T U)
    (w : W c S) (gs : Disjoint G S) (sub : T ∪ U ⊆ G)
    (cost : ∀ V ⊆ S, Square W d e (G ∪ V) → R c k (X ∪ V))
    (full : Full C R d e T U) : Many R c k X S (C d) := by
  intro i
  obtain ⟨l,ne,sq⟩ := guardedColumn h nf n p q tu w gs sub full i
  exact ⟨l,ne,cost _ inter_subset_left sq⟩

theorem testFullWide (h : Counter W C R) (nf : Low W) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (tu : Disjoint T U)
    (w : W c S) (gs : Disjoint G S) (sub : T ∪ U ⊆ G)
    (cost : ∀ V ⊆ S, Square W d e (G ∪ V) → R c k (X ∪ V))
    (full : Full C R d e T U) : Test R c k X S (C d) (C e) := by
  have m := flexWide h nf n p q tu w gs sub cost full
  refine ⟨.inl m,?_⟩
  by_cases r : Full C R e d T U
  · exact .inl ⟨m,flexWide h nf (turnRoles n) p q tu w gs sub
      (fun V v t => cost V v (reverseSquare t)) r⟩
  obtain ⟨j,col⟩ := full
  obtain ⟨l,hit⟩ := extraAtTriple h nf n p w (gs.mono_left (subset_union_left.trans sub))
  unfold Full at r
  push Not at r
  obtain ⟨i,miss⟩ := r l
  exact .inr ⟨l,i,cost _ (inter_subset_left.trans inter_subset_left)
    (oneCell h n p q tu (gs.symm.mono_right (subset_union_right.trans sub)) sub col hit miss)⟩

theorem testStockWide (h : Counter W C R) (no : ¬ EightTriple W) (nf : Low W)
    (n : Roles a b c d e) (t : P W G [a,a,b,b,c,c]) (w : W c S) (gs : Disjoint G S)
    (cost : ∀ V ⊆ S, Square W d e (G ∪ V) → R c k (X ∪ V)) :
    Test R c k X S (C d) (C e) := by
  have perm : ([0,0,1,1,2,2] : List I).Perm [0,1,2,0,1,2] := by decide
  have z : P W G ([a,b,c] ++ [a,b,c]) := t.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,U,sub,tu,p,q⟩ := z.pieces
  rcases chooseSide h no n p q sub tu with sq|l|r
  · have base : R c k X := by simpa using cost ∅ (empty_subset _) (by simpa using sq)
    have all (D : I → Finset α) : Many R c k X S D := by
      intro i
      obtain ⟨j,ne⟩ := exists_ne i
      exact ⟨j,ne,(h.rule c k).1 _ _ subset_union_left base⟩
    exact ⟨.inl (all _),.inl ⟨all _,all _⟩⟩
  · exact testFullWide h nf n p q tu w gs sub cost l
  exact swapTest (testFullWide h nf (turnRoles n) q p tu.symm w gs
    ((union_comm U T).subset.trans sub) (fun V v t => cost V v (reverseSquare t)) r)


theorem costTestWide (h : Counter W C R) (no : ¬ EightTriple W) (nf : Low W)
    (n : Roles a b c d e)
    (mn : ∀ H, Pivot W R c k H → (G \ C c k).card ≤ (H \ C c k).card)
    (miss : ¬ R c k G)
    (x : P W X [a,a,b,b]) (y : P W Y [a,a,b,b]) (xy : Disjoint X Y)
    (sub : X ∪ Y ⊆ G) (many : 3 ≤ (touch (Ordinary (C c) k) Y).card) :
    Test R c k X (C c k \ G) (C d) (C e) := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles d e c a b := ⟨de,cd.symm,ad.symm,bd.symm,ce.symm,ae.symm,be.symm,ac.symm,bc.symm,ab⟩
  have w : W c (C c k \ G) := h.ok c k _ sdiff_subset
    (not_not.mp (mt ((h.rule c k).2 G).mpr miss))
  have no4 : ¬ P W (univ \ Y) (List.replicate 4 c) :=
    fun g => no ⟨c,a,b,ac.symm,bc.symm,ab,.inl ((g.join y sdiff_disjoint).up (subset_univ _))⟩
  obtain ⟨L,size,win,r⟩ := hits (m := 2) h c Y rfl no4
  let F := L.biUnion (C c) ∩ Y
  have fg : F ⊆ Y := inter_subset_right
  have off : Disjoint (C c k) F := by
    apply disjoint_left.mpr
    intro z zk zf
    obtain ⟨i,hi,zi⟩ := mem_biUnion.mp (mem_inter.mp zf).1
    have ne : k ≠ i := fun eq => miss ((h.rule c k).1 _ _ (subset_union_right.trans sub)
      (win k (eq.symm ▸ hi)))
    exact disjoint_left.mp (h.hd c ne) zk zi
  have inc : X ∪ F ⊆ G := (union_subset_union (Subset.refl _) fg).trans sub
  apply testStockWide h no nf ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ (x.join r (xy.mono_right fg)) w
    (disjoint_sdiff.mono_left inc)
  intro V vs sq
  by_contra hv
  have bad : ¬ R c k (X ∪ F ∪ V) := by
    intro t
    apply hv
    apply (h.rule c k).1 _ _ _ ((mms_self_dual_local (h.rule c k) _).mpr t)
    intro z hz
    obtain ⟨zk,zz⟩ := mem_inter.mp hz
    rcases mem_union.mp zz with g|v
    · exact mem_union_left _ ((mem_union.mp g).resolve_right (disjoint_left.mp off zk))
    exact mem_union_right _ v
  have le := mn _ ⟨d,e,a,b,n',sq,bad⟩
  have back := (eq_of_subset_of_card_le
    (show (X ∪ F ∪ V) \ C c k ⊆ G \ C c k by
      intro z hz
      obtain ⟨q,nk⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨inc ((mem_union.mp q).resolve_right fun v =>
        nk (mem_sdiff.mp (vs v)).1),nk⟩) le).symm.subset
  have small : touch (Ordinary (C c) k) Y ⊆ L := by
    intro i hi
    obtain ⟨z,zi,zy⟩ := not_disjoint_iff.mp (touched.mp hi)
    have ne : i ≠ k := by
      intro eq
      simp [Ordinary,eq] at zi
    have dz : z ∈ C c i := by simpa [Ordinary,ne] using zi
    have nk : z ∉ C c k := disjoint_left.mp (h.hd c ne) dz
    have q := (mem_sdiff.mp (back (mem_sdiff.mpr ⟨sub (mem_union_right _ zy),nk⟩))).1
    have zf := (mem_union.mp ((mem_union.mp q).resolve_right fun v =>
      nk (mem_sdiff.mp (vs v)).1)).resolve_left (disjoint_left.mp xy.symm zy)
    obtain ⟨l,hl,zl⟩ := mem_biUnion.mp (mem_inter.mp zf).1
    by_contra ni
    exact disjoint_left.mp (h.hd c (show i ≠ l from fun eq => ni (eq.symm ▸ hl))) dz zl
  have := card_le_card small
  omega


theorem sidedWide (h : Counter W C R) (no : ¬ EightTriple W) (nf : Low W)
    (n : Roles a b c d e)
    (mn : ∀ H, Pivot W R c k H → (G \ C c k).card ≤ (H \ C c k).card)
    (miss : ¬ R c k G) (sub : X ∪ Y ⊆ G) (xy : Disjoint X Y)
    (x : P W X [a,a,a,a]) (y : P W Y [b,b,b,b])
    (many : 2 ≤ (touch (Ordinary (C c) k) X).card)
    (tight : ∀ H ⊆ X, P W H [a,a,a,a] → X ⊆ H) : False := by
  obtain ⟨A,B,subx,off,xx,xb,big⟩ := chooseFirst x many tight
  have ax := subset_union_left.trans subx
  have bx := subset_union_right.trans subx
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  obtain ⟨Z,L,zy,zl,z,l,g⟩ := addOne y big (fun J jy j =>
    threeTouches h no ab ac bc miss ((union_subset_union ax jy).trans sub) xx j
      (Disjoint.mono ax jy xy))
  have ly := subset_union_right.trans zy
  have light : 1 ≤ (touch (Ordinary (C c) k) B).card := by
    have w : P W Y ([b,b] ++ [b,b]) := y
    obtain ⟨M,N,u,mn',m,o⟩ := w.pieces
    have my := subset_union_left.trans u
    have ny := subset_union_right.trans u
    exact oneTouch h no ab ac bc miss ((union_subset_union bx my).trans sub) xb m
      (x.join o (xy.mono_right ny)) (Disjoint.mono bx my xy)
      (disjoint_union_right.mpr ⟨xy.symm.mono_left my,mn'⟩)
  obtain ⟨U,V,ul,uv,u,v,bg⟩ := addTwo l light (fun J jl j =>
    threeTouches h no ab ac bc miss ((union_subset_union bx (jl.trans ly)).trans sub) xb j
      (Disjoint.mono bx (jl.trans ly) xy))
  have uy := (subset_union_left.trans ul).trans ly
  have vy := (subset_union_right.trans ul).trans ly
  have zv := zl.mono_right (subset_union_right.trans ul)
  have ym : Z ∪ V ⊆ Y := union_subset (subset_union_left.trans zy) vy
  have pq : Disjoint (A ∪ (Z ∪ V)) (B ∪ U) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨off,Disjoint.mono ax uy xy⟩,
     disjoint_union_right.mpr ⟨Disjoint.mono ym bx xy.symm,
       disjoint_union_left.mpr ⟨zl.mono_right (subset_union_left.trans ul),uv.symm⟩⟩⟩
  have inc := union_subset_union ax ym
  have inc' := union_subset_union bx uy
  have all := (union_subset inc inc').trans sub
  have p : P W (A ∪ (Z ∪ V)) [a,a,b,b] := xx.join (z.join v zv) (Disjoint.mono ax ym xy)
  have q : P W (B ∪ U) [a,a,b,b] := xb.join u (Disjoint.mono bx uy xy)
  have gp := g.trans (card_le_card (touch_up
    (union_subset_union (Subset.refl A) (show Z ⊆ Z ∪ V from subset_union_left))))
  exact clash h pq (disjoint_sdiff.mono_left (inc.trans sub))
    (disjoint_sdiff.mono_left (inc'.trans sub)) (costTestWide h no nf n mn miss p q pq all bg)
    (costTestWide h no nf n mn miss q p pq.symm ((union_subset inc' inc).trans sub) gp)

theorem costlySquareWide (h : Counter W C R) (no : ¬ EightTriple W) (nf : Low W)
    (init : Pivot W R c k G) : False := by
  obtain ⟨H,hh,lo⟩ := exists_min_image ((univ : Finset (Finset α)).filter (Pivot W R c k))
    (fun s => (s \ C c k).card) ⟨G,mem_filter.mpr ⟨mem_univ _,init⟩⟩
  have mn := fun J (q : Pivot W R c k J) => lo J (mem_filter.mpr ⟨mem_univ _,q⟩)
  obtain ⟨a,b,d,e,n,sq,miss⟩ := (mem_filter.mp hh).2
  have w : P W H ([a,a,a,a] ++ [b,b,b,b]) := sq
  obtain ⟨A,B,s,o,u,v⟩ := w.pieces
  obtain ⟨X,sx,x,tx⟩ := trimFour u
  obtain ⟨Y,sy,y,ty⟩ := trimFour v
  have xy := Disjoint.mono sx sy o
  have sub := (union_subset_union sx sy).trans s
  by_cases many : 2 ≤ (touch (Ordinary (C c) k) X).card
  · exact sidedWide h no nf n mn miss sub xy x y many tx
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles b a c d e := ⟨ab.symm,bc,bd,be,ac,ad,ae,cd,ce,de⟩
  apply sidedWide h no nf n' mn miss ((union_comm Y X).subset.trans sub) xy.symm y x _ ty
  have xx : P W X ([a,a] ++ [a,a]) := x
  have yy : P W Y ([b,b,b] ++ [b]) := y
  obtain ⟨_,_,sx',_,p,_⟩ := xx.pieces
  obtain ⟨_,_,sy',_,q,_⟩ := yy.pieces
  have ax := subset_union_left.trans sx'
  have by' := subset_union_left.trans sy'
  have big := threeTouches h no ab ac bc miss ((union_subset_union ax by').trans sub)
    p q (Disjoint.mono ax by' xy)
  have size := big.trans (card_le_card (touch_up (union_subset_union ax by')))
  have le : touch (Ordinary (C c) k) (X ∪ Y) ⊆
      touch (Ordinary (C c) k) X ∪ touch (Ordinary (C c) k) Y := by
    intro i hi
    obtain ⟨z,zd,zu⟩ := not_disjoint_iff.mp (touched.mp hi)
    rcases mem_union.mp zu with xz|yz
    · exact mem_union_left _ (touched.mpr (not_disjoint_iff.mpr ⟨z,zd,xz⟩))
    exact mem_union_right _ (touched.mpr (not_disjoint_iff.mpr ⟨z,zd,yz⟩))
  have := size.trans ((card_le_card le).trans (card_union_le _ _))
  omega

theorem excludeExtraWide (h : Counter (Accepts R) C R) (no : ¬ EightTriple (Accepts R))
    (ab : a ≠ b) (p : Extra (Accepts R) a b) : False := by
  have low : Low (Accepts R) := by
    intro M hi
    apply endgame h _ hi
    rintro ⟨i,j,k,ij,ik,jk,r⟩
    exact no ⟨i,j,k,ij,ik,jk,.inr r⟩
  obtain ⟨c,ca,cb,w⟩ := p
  have fill : ∀ a b c : Fin 5, ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d := by decide
  obtain ⟨d,ad,bd,cd⟩ := fill a b c
  obtain ⟨e,_,ae,be,ce,de⟩ := missing ab ca.symm ad cb.symm bd cd
  have raw : P (Accepts R) univ ([a,a,a,a,b,b,b,b] ++ [c]) := w
  obtain ⟨X,Y,_,xy,sq,z⟩ := raw.pieces
  obtain ⟨S,sy,⟨k,hit⟩,_,_⟩ := (show mms_pack_slots (Accepts R) ∅ Y [(c,false)] from z)
  have miss : ¬ R c k X := fun u => MmsOrientation.intersect (h.rule c k) u hit
    (fun _ _ g v => disjoint_left.mp xy g (sy v))
  exact costlySquareWide h no low (G := X) (c := c) (k := k)
    ⟨a,b,d,e,⟨ab,ca.symm,ad,ae,cb.symm,bd,be,cd,ce,de⟩,sq,miss⟩

theorem eightOfFive (h : Counter (Accepts R) C R) : EightTriple (Accepts R) := by
  by_contra no
  have n : Roles 0 1 2 3 4 := by unfold Roles; decide
  have sq := squareOf222 h (switchRows n) (get222 h (switchRows n))
  rcases eitherExtra h n sq with x|x
  · exact excludeExtraWide h no (by decide) x
  exact excludeExtraWide h no (by decide) x

omit [Fintype α] in
theorem shrinkAccepted (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (L : List I) (p : P (Accepts R) G L) : P W G L := by
  induction L generalizing G with
  | nil => exact True.intro
  | cons i L ih =>
    change mms_pack_slots (Accepts R) ∅ G ((i,false) :: L.map fun t => (t,false)) at p
    obtain ⟨S,s,⟨j,v⟩,f,z⟩ := p
    have w : W i (C i j ∩ S) := ok i j _ inter_subset_left ((mms_self_dual_local (hr i j) _).mpr v)
    have t : P W (G \ S) L := ih z
    exact ⟨_,inter_subset_right.trans s,w,fun b => (f b).mono_left inter_subset_right,
      t.up (sdiff_subset_sdiff (Subset.refl _) inter_subset_right)⟩
end
end MmsSpares

open MmsSpares MmsNext MmsGuard MmsCube Finset in
theorem mms_five_or_eight_on_three {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun t => (t,false)) ∨
    ∃ x y z : Fin 5, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (mms_pack_slots W ∅ Finset.univ ([x,x,x,x,y,y,z,z].map fun t => (t,false)) ∨
       mms_pack_slots W ∅ Finset.univ ([x,x,x,y,y,y,z,z].map fun t => (t,false))) := by
  by_cases r : P (Accepts R) univ [0,1,2,3,4]
  · exact .inl (shrinkAccepted hr ok _ r)
  have h : Counter (Accepts R) C R := ⟨hd,hr,fun _ j _ _ w => ⟨j,w⟩,r⟩
  obtain ⟨i,j,k,ij,ik,jk,p⟩ := eightOfFive h
  exact .inr ⟨i,j,k,ij,ik,jk,p.imp (shrinkAccepted hr ok [i,i,i,i,j,j,k,k])
    (shrinkAccepted hr ok [i,i,i,j,j,j,k,k])⟩
