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
# mms_four_four_one_to_four_two_one_one

Topic: fair_division   Node: 0c917dae228e

Provenance: helper lemma. OP-4106, IN-3036, toward mms_four_four_one_to_eight_triple. See state/campaigns/subadditive_half_mms_five/columns.md and fixed_class.md. Compare arXiv:2502.05141 and arXiv:2612.31277 §4.

On a finite set each of five rows has five disjoint classes with monotone self-dual rules. A win is an accepted subset of one class. If four wins each for two different rows and one win for a third fit disjointly in a pool, either all five rows have disjoint wins, or there are eight disjoint wins for distinct rows with multiplicities 4,2,2 or 3,3,2 or 4,2,1,1.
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

def Fork (W : I → Finset α → Prop) : Prop :=
  ∃ a b c d e, Roles a b c d e ∧ P W univ [d,d,d,d,c,c,a,b]

theorem moreHits (h : Counter W C R) (nf : ¬ Fork W) (n : Roles a b c d e)
    (t : P W T [a,b,c]) (w : W c S) (ts : Disjoint T S) (i : I) :
    ∃ l, l ≠ i ∧ R d l (T ∪ S) := by
  have no4 : ¬ P W (univ \ (T ∪ S)) (List.replicate 4 d) := by
    intro r
    have perm : ([0,1,2,2] : List I).Perm [2,2,0,1] := by decide
    exact nf ⟨a,b,c,d,e,n,(r.join ((t.join (one w) ts).shuffle
      (perm.map ![a,b,c,d,e])) sdiff_disjoint).up (subset_univ _)⟩
  obtain ⟨L,sz,win,_⟩ := hits (m := 2) h d _ rfl no4
  have ne : (L.erase i).Nonempty := card_pos.mp (by
    by_cases g : i ∈ L
    · rw [card_erase_of_mem g, sz]; decide
    rw [erase_eq_of_notMem g, sz]; decide)
  obtain ⟨l,g⟩ := ne
  exact ⟨l,(mem_erase.mp g).1,win l (mem_erase.mp g).2⟩

theorem oneCell (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (tu : Disjoint T U)
    (su : Disjoint S U) (sub : T ∪ U ⊆ G) (col : ∀ l, Arrow C R d e T U l j)
    (hit : R d i (T ∪ S)) (miss : ¬ Arrow C R e d T U k i) :
    Square W d e (G ∪ (S ∩ C d i ∩ C e k)) := by
  let F := (T ∩ C d i) ∪ (S ∩ C d i ∩ C e k)
  have w (l) : R e l (U ∪ F) := by
    by_cases eq : l = k
    · subst l
      refine h.cover n q (h.loc hit)
        ((disjoint_union_right.mpr ⟨tu.symm,su.symm⟩).mono_right inter_subset_right)
        subset_union_left ?_
      intro x hx xe
      obtain ⟨di,xx⟩ := mem_inter.mp hx
      exact mem_union_right _ (Or.elim (mem_union.mp xx)
        (fun t => mem_union_left _ (mem_inter.mpr ⟨t,di⟩))
        (fun s => mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨s,di⟩,xe⟩)))
    exact (h.rule e l).1 _ _ (union_subset_union (Subset.refl _) subset_union_left)
      (reverseAll h (turnRoles n) p q tu miss l eq)
  have dp := allBut (S := T ∪ (U ∩ C e j)) h i (fun l _ => col l)
  have ep := allBut (S := U ∪ F) h j (fun l _ => w l)
  have fs : F ⊆ C d i := union_subset inter_subset_right (inter_subset_left.trans inter_subset_right)
  have off : Disjoint ((T ∪ (U ∩ C e j)) \ C d i) ((U ∪ F) \ C e j) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,nd⟩ := mem_sdiff.mp hx
    obtain ⟨v,ne⟩ := mem_sdiff.mp hy
    exact disjoint_left.mp tu ((mem_union.mp u).resolve_right fun g => ne (mem_inter.mp g).2)
      ((mem_union.mp v).resolve_right fun g => nd (fs g))
  apply (dp.join ep off).up
  exact union_subset (sdiff_subset.trans
    ((union_subset_union (Subset.refl _) inter_subset_left).trans (sub.trans subset_union_left)))
    (sdiff_subset.trans (union_subset ((subset_union_right.trans sub).trans subset_union_left)
      (union_subset_union (inter_subset_left.trans (subset_union_left.trans sub)) (Subset.refl _))))

def Many (R : I → I → Finset α → Prop) (c k : I) (X S : Finset α) (D : I → Finset α) :=
  ∀ i, ∃ l, l ≠ i ∧ R c k (X ∪ (S ∩ D l))

def Narrow (R : I → I → Finset α → Prop) (c k : I) (X S : Finset α)
    (D E : I → Finset α) :=
  ∃ i j, R c k (X ∪ (S ∩ D i ∩ E j))

def Test (R : I → I → Finset α → Prop) (c k : I) (X S : Finset α)
    (D E : I → Finset α) :=
  (Many R c k X S D ∨ Many R c k X S E) ∧
    ((Many R c k X S D ∧ Many R c k X S E) ∨ Narrow R c k X S D E)

theorem swapTest (t : Test R c k X S (C e) (C d)) : Test R c k X S (C d) (C e) := by
  refine ⟨t.1.symm, t.2.imp And.symm ?_⟩
  rintro ⟨i,j,w⟩
  exact ⟨j,i,by rw [inter_assoc,inter_comm (C d j),← inter_assoc]; exact w⟩

theorem flex (h : Counter W C R) (nf : ¬ Fork W) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (tu : Disjoint T U)
    (w : W c S) (gs : Disjoint G S) (sub : T ∪ U ⊆ G)
    (cost : ∀ V ⊆ S, Square W d e (G ∪ V) → R c k (X ∪ V))
    (full : Full C R d e T U) : Many R c k X S (C d) := by
  obtain ⟨j,col⟩ := full
  intro i
  obtain ⟨l,ne,hit⟩ := moreHits h nf n p w (gs.mono_left (subset_union_left.trans sub)) i
  refine ⟨l,ne,cost _ inter_subset_left ?_⟩
  exact P.up (localSlice h n q tu (gs.symm.mono_right (subset_union_right.trans sub))
    (fun r _ => col r) hit sub) (union_subset_union (Subset.refl _) sdiff_subset)

theorem testFull (h : Counter W C R) (nf : ¬ Fork W) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (tu : Disjoint T U)
    (w : W c S) (gs : Disjoint G S) (sub : T ∪ U ⊆ G)
    (cost : ∀ V ⊆ S, Square W d e (G ∪ V) → R c k (X ∪ V))
    (full : Full C R d e T U) : Test R c k X S (C d) (C e) := by
  have m := flex h nf n p q tu w gs sub cost full
  refine ⟨.inl m,?_⟩
  by_cases r : Full C R e d T U
  · exact .inl ⟨m,flex h nf (turnRoles n) p q tu w gs sub
      (fun V v t => cost V v (reverseSquare t)) r⟩
  obtain ⟨j,col⟩ := full
  obtain ⟨l,_,hit⟩ := moreHits h nf n p w (gs.mono_left (subset_union_left.trans sub)) 0
  unfold Full at r
  push Not at r
  obtain ⟨i,miss⟩ := r l
  exact .inr ⟨l,i,cost _ (inter_subset_left.trans inter_subset_left)
    (oneCell h n p q tu (gs.symm.mono_right (subset_union_right.trans sub)) sub col hit miss)⟩

theorem testStock (h : Counter W C R) (no : ¬ EightTriple W) (nf : ¬ Fork W)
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
  · exact testFull h nf n p q tu w gs sub cost l
  exact swapTest (testFull h nf (turnRoles n) q p tu.symm w gs
    ((union_comm U T).subset.trans sub) (fun V v t => cost V v (reverseSquare t)) r)


theorem clash (h : Counter W C R) (xy : Disjoint X Y) (xs : Disjoint X S)
    (ys : Disjoint Y S) (t : Test R c k X S (C d) (C e))
    (u : Test R c k Y S (C d) (C e)) : False := by
  have dis {r : I} (m : Many R c k Y S (C r)) (i : I)
      (p : R c k (X ∪ (S ∩ C r i))) : False := by
    obtain ⟨l,li,q⟩ := m i
    have off : Disjoint (X ∪ (S ∩ C r i)) (Y ∪ (S ∩ C r l)) :=
      disjoint_union_left.mpr
        ⟨disjoint_union_right.mpr ⟨xy,xs.mono_right inter_subset_left⟩,
         disjoint_union_right.mpr ⟨ys.symm.mono_left inter_subset_left,
           Disjoint.mono inter_subset_right inter_subset_right (h.hd r li.symm)⟩⟩
    exact MmsOrientation.intersect (h.rule c k) p q (fun _ _ a b => disjoint_left.mp off a b)
  rcases t.2 with ⟨p,q⟩|⟨i,j,cell⟩
  · rcases u.1 with a|b
    · obtain ⟨l,_,w⟩ := p 0
      exact dis a l w
    obtain ⟨l,_,w⟩ := q 0
    exact dis b l w
  rcases u.1 with a|b
  · exact dis a i ((h.rule c k).1 _ _ (union_subset_union (Subset.refl _) inter_subset_left) cell)
  exact dis b j ((h.rule c k).1 _ _ (union_subset_union (Subset.refl _)
    (subset_inter (inter_subset_left.trans inter_subset_left) inter_subset_right)) cell)

def Ordinary (D : I → Finset α) (k : I) (j : I) := if j = k then ∅ else D j

def Pivot (W : I → Finset α → Prop) (R : I → I → Finset α → Prop)
    (c k : I) (G : Finset α) :=
  ∃ a b d e, Roles a b c d e ∧ Square W a b G ∧ ¬ R c k G

theorem costTest (h : Counter W C R) (no : ¬ EightTriple W) (nf : ¬ Fork W)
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
  apply testStock h no nf ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ (x.join r (xy.mono_right fg)) w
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


theorem threeTouches (h : Counter W C R) (no : ¬ EightTriple W)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (miss : ¬ R c k G) (sub : X ∪ Y ⊆ G)
    (x : P W X [a,a]) (y : P W Y [b,b,b]) (xy : Disjoint X Y) :
    3 ≤ (touch (Ordinary (C c) k) (X ∪ Y)).card := by
  have bad : ¬ P W (univ \ (X ∪ Y)) (List.replicate 3 c) := by
    intro w
    exact no ⟨c,b,a,bc.symm,ac.symm,ab.symm,.inr
      ((w.join ((y.join x xy.symm).up (union_comm Y X).subset) sdiff_disjoint).up (subset_univ _))⟩
  obtain ⟨L,sz,win,_⟩ := hits (m := 3) h c _ rfl bad
  rw [← sz]
  apply card_le_card
  intro l hl
  have ne : l ≠ k := fun eq => miss ((h.rule c k).1 _ _ sub (win k (eq ▸ hl)))
  apply touched.mpr
  simp only [Ordinary,if_neg ne]
  intro off
  exact MmsOrientation.intersect (h.rule c l) (win l hl) (win l hl)
    (fun _ z g _ => disjoint_left.mp off z g)

theorem oneTouch (h : Counter W C R) (no : ¬ EightTriple W)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (miss : ¬ R c k G) (sub : X ∪ Y ⊆ G)
    (x : P W X [a,a]) (y : P W Y [b,b])
    (res : P W S [a,a,a,a,b,b]) (xy : Disjoint X Y) (ys : Disjoint Y S) :
    1 ≤ (touch (Ordinary (C c) k) X).card := by
  have bad : ¬ P W (univ \ (X ∪ Y)) (List.replicate 4 c) :=
    fun w => no ⟨c,a,b,ac.symm,bc.symm,ab,.inl ((w.join (x.join y xy) sdiff_disjoint).up (subset_univ _))⟩
  obtain ⟨L,sz,win,r⟩ := hits (m := 2) h c _ rfl bad
  by_contra! few
  have empty := card_eq_zero.mp (show (touch (Ordinary (C c) k) X).card = 0 by omega)
  have two : P W Y [c,c] := by
    apply P.up r
    intro z hz
    obtain ⟨zl,g⟩ := mem_inter.mp hz
    obtain ⟨l,hl,zz⟩ := mem_biUnion.mp zl
    have ne : l ≠ k := fun eq => miss ((h.rule c k).1 _ _ sub (win k (eq ▸ hl)))
    have zt : z ∈ Ordinary (C c) k l := by simpa [Ordinary,ne] using zz
    exact (mem_union.mp g).resolve_left fun xx =>
      notMem_empty l (empty ▸ (touched.mpr (not_disjoint_iff.mpr ⟨z,zt,xx⟩)))
  exact no ⟨a,b,c,ab,ac,bc,.inl ((res.join two ys.symm).up (subset_univ _))⟩

theorem chooseFirst {D : I → Finset α} (p : P W X [a,a,a,a])
    (many : 2 ≤ (touch D X).card)
    (tight : ∀ H ⊆ X, P W H [a,a,a,a] → X ⊆ H) :
    ∃ U V, U ∪ V ⊆ X ∧ Disjoint U V ∧ P W U [a,a] ∧
      P W V [a,a] ∧ 2 ≤ (touch D U).card := by
  obtain ⟨f,w,s,fd⟩ := (reps (n := 4)).mp p
  have inc : univ.biUnion f ⊆ X := biUnion_subset.mpr fun t _ => s t
  have all : P W (univ.biUnion f) (List.replicate 4 a) := reps.mpr
    ⟨f,w,fun t => subset_biUnion_of_mem f (mem_univ t),fd⟩
  have big : ∃ L : Finset (Fin 4), L.card = 2 ∧ 2 ≤ (touch D (L.biUnion f)).card := by
    by_contra! few
    have small := gatherTwoSlots 0 (by decide : 2 ≤ 4) D X ∅ f
      ((tight _ inc all).trans subset_union_left) (Nat.zero_le _)
      (by intro L l; rw [union_empty]; exact Nat.le_of_lt_succ (few L l))
    omega
  obtain ⟨L,l,size⟩ := big
  obtain ⟨J,sub,off,u,v⟩ := MmsRotate.splitTwo (m := 2) w fd L l rfl
  exact ⟨_,_,sub.trans inc,off,u,v,size⟩

theorem addOne {D : I → Finset α} (p : P W X [a,a,a,a])
    (many : 2 ≤ (touch D Y).card)
    (all : ∀ J ⊆ X, P W J [a,a,a] → 3 ≤ (touch D (Y ∪ J)).card) :
    ∃ U V, U ∪ V ⊆ X ∧ Disjoint U V ∧ P W U [a] ∧
      P W V [a,a,a] ∧ 3 ≤ (touch D (Y ∪ U)).card := by
  obtain ⟨f,w,s,fd⟩ := (reps (n := 4)).mp p
  have inc : univ.biUnion f ⊆ X := biUnion_subset.mpr fun t _ => s t
  have three : P W (univ.biUnion f) (List.replicate 3 a) := reps.mpr
    (subfamily w fd (by simp))
  have big := all _ inc three
  have ex : ∃ i, 3 ≤ (touch D (Y ∪ f i)).card := by
    by_contra! few
    have le : touch D (Y ∪ univ.biUnion f) ⊆ touch D Y := by
      intro l hl
      obtain ⟨z,zd,zu⟩ := not_disjoint_iff.mp (touched.mp hl)
      rcases mem_union.mp zu with zy|zz
      · exact touched.mpr (not_disjoint_iff.mpr ⟨z,zd,zy⟩)
      obtain ⟨i,_,zi⟩ := mem_biUnion.mp zz
      have eq := eq_of_subset_of_card_le (touch_up (C := D) (show Y ⊆ Y ∪ f i from subset_union_left))
        (le_trans (Nat.le_of_lt_succ (few i)) many)
      rw [eq]
      exact touched.mpr (not_disjoint_iff.mpr ⟨z,zd,mem_union_right _ zi⟩)
    have inc' : touch D Y ⊆ touch D (Y ∪ f 0) := touch_up subset_union_left
    have := card_le_card (le.trans inc')
    have := few 0
    omega
  obtain ⟨i,z⟩ := ex
  let J := univ.erase i
  have sz : 3 ≤ J.card := by simp [J]
  have rest : P W (J.biUnion f) (List.replicate 3 a) := reps.mpr (subfamily w fd sz)
  exact ⟨_,_,union_subset (s i) (biUnion_subset.mpr fun t _ => s t),
    (disjoint_biUnion_right _ _ _).mpr fun j hj => fd (mem_erase.mp hj).1.symm,one (w i),rest,z⟩


theorem addTwo {D : I → Finset α} (p : P W X [a,a,a])
    (many : 1 ≤ (touch D Y).card)
    (all : ∀ J ⊆ X, P W J [a,a,a] → 3 ≤ (touch D (Y ∪ J)).card) :
    ∃ U V, U ∪ V ⊆ X ∧ Disjoint U V ∧ P W U [a,a] ∧
      P W V [a] ∧ 3 ≤ (touch D (Y ∪ U)).card := by
  obtain ⟨f,w,s,fd⟩ := (reps (n := 3)).mp p
  have inc : univ.biUnion f ⊆ X := biUnion_subset.mpr fun t _ => s t
  have three : P W (univ.biUnion f) (List.replicate 3 a) := reps.mpr
    ⟨f,w,fun t => subset_biUnion_of_mem f (mem_univ t),fd⟩
  have big := all _ inc three
  have ex : ∃ L : Finset (Fin 3), L.card = 2 ∧ 3 ≤ (touch D (L.biUnion f ∪ Y)).card := by
    by_contra! few
    have small := gatherTwoSlots 1 (by decide : 2 ≤ 3) D (Y ∪ univ.biUnion f) Y f
      (union_comm _ _).subset many (fun L l => Nat.le_of_lt_succ (few L l))
    omega
  obtain ⟨L,l,size⟩ := ex
  obtain ⟨J,sub,off,u,v⟩ := MmsRotate.splitTwo (m := 1) w fd L l rfl
  exact ⟨_,_,sub.trans inc,off,u,v,by rw [union_comm]; exact size⟩

theorem sided (h : Counter W C R) (no : ¬ EightTriple W) (nf : ¬ Fork W)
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
    (disjoint_sdiff.mono_left (inc'.trans sub)) (costTest h no nf n mn miss p q pq all bg)
    (costTest h no nf n mn miss q p pq.symm ((union_subset inc' inc).trans sub) gp)

theorem trimFour (p : P W G [a,a,a,a]) :
    ∃ X ⊆ G, P W X [a,a,a,a] ∧ ∀ H ⊆ X, P W H [a,a,a,a] → X ⊆ H := by
  obtain ⟨X,hx,mn⟩ := exists_min_image (G.powerset.filter fun s => P W s [a,a,a,a]) Finset.card
    ⟨G,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),p⟩⟩
  obtain ⟨sub,x⟩ := mem_filter.mp hx
  have xg := mem_powerset.mp sub
  exact ⟨X,xg,x,fun H hs q => (eq_of_subset_of_card_le hs
    (mn H (mem_filter.mpr ⟨mem_powerset.mpr (hs.trans xg),q⟩))).symm.subset⟩

theorem costlySquare (h : Counter W C R) (no : ¬ EightTriple W) (nf : ¬ Fork W)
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
  · exact sided h no nf n mn miss sub xy x y many tx
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles b a c d e := ⟨ab.symm,bc,bd,be,ac,ad,ae,cd,ce,de⟩
  apply sided h no nf n' mn miss ((union_comm Y X).subset.trans sub) xy.symm y x _ ty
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
end
end MmsSpares


open MmsNext MmsGuard MmsCube MmsSpares MmsNarrow

theorem mms_four_four_one_to_four_two_one_one {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (loc : ∀ i X, W i X → ∃ j, X ⊆ C i j ∧ R i j X)
    (G : Finset α) (a b c d e : Fin 5)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (p : mms_pack_slots W ∅ G ([a,a,a,a,b,b,b,b,c].map fun x => (x,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)) ∨
    (∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (mms_pack_slots W ∅ Finset.univ ([i,i,i,i,j,j,k,k].map fun x => (x,false)) ∨
       mms_pack_slots W ∅ Finset.univ ([i,i,i,j,j,j,k,k].map fun x => (x,false)))) ∨
    ∃ i j k l : Fin 5, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      mms_pack_slots W ∅ Finset.univ ([i,i,i,i,j,j,k,l].map fun x => (x,false)) := by
  by_cases r : P W Finset.univ [0,1,2,3,4]
  · exact .inl r
  have h : Counter W C R := ⟨hd,hr,ok,r⟩
  by_cases rr : EightTriple W
  · exact .inr (.inl rr)
  by_cases f : Fork W
  · obtain ⟨u,v,w,x,y,⟨uv,uw,ux,_,vw,vx,_,wx,_,_⟩,s⟩ := f
    exact .inr (.inr ⟨x,w,u,v,wx.symm,ux.symm,vx.symm,uw.symm,vw.symm,uv,s⟩)
  have raw : P W G ([a,a,a,a,b,b,b,b] ++ [c]) := p
  obtain ⟨X,Y,_,xy,sq,z⟩ := raw.pieces
  obtain ⟨S,sy,win,_,_⟩ := (show mms_pack_slots W ∅ Y [(c,false)] from z)
  obtain ⟨k,_,hit⟩ := loc c S win
  have miss : ¬ R c k X := fun w => MmsOrientation.intersect (hr c k) w hit
    (fun _ _ g u => Finset.disjoint_left.mp xy g (sy u))
  exact (costlySquare h rr f (G := X) (c := c) (k := k)
    ⟨a,b,d,e,⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩,sq,miss⟩).elim
