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
import AFTD.Kb.GameTheoryEconomics.MmsThreeThreeOneOneRainbow
import AFTD.Kb.GameTheoryEconomics.MmsFiveOrThreeThreeTwo
import AFTD.Kb.GameTheoryEconomics.MmsSquareExclusivePairs

/-!
# mms_five_or_five_five

Topic: fair_division   Node: 2a0264a156e7

Provenance: helper lemma. OP-4106, IN-3060. Toward subadditive_half_mms_five. Compare arXiv:2502.05141, arXiv:2612.31277 §4, the 34-good result 2026-12-27-op-4106-2, subadditive_half_mms_five_41 and subadditive_half_mms_five_eight_on_three. See state/campaigns/subadditive_half_mms_five/ten.md.

On a finite set, each of five rows has five disjoint classes with monotone self-dual winning rules. Each accepted subset of a class wins for its row. Then either five disjoint wins represent the five rows or two distinct rows have ten disjoint wins with five each.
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

def Free55 (W : I → Finset α → Prop) :=
  ∀ a b, a ≠ b → ¬ Ten W a b

theorem lowAccepted55 (h : Counter (Accepts R) C R) : Low (Accepts R) := by
  let L : I → Finset α → Prop := fun i X => ∃ j, X ⊆ C i j ∧ R i j X
  have good : ∀ i j X, X ⊆ C i j → R i j X → L i X := fun _ j _ u v => ⟨j,u,v⟩
  have hl : Counter L C R := by
    refine ⟨h.hd,h.rule,good,?_⟩
    intro p
    have mo : ∀ (l : List I) (G : Finset α), P L G l → P (Accepts R) G l := by
      intro l
      induction l with
      | nil => exact fun _ _ => True.intro
      | cons i l ih =>
        intro G p
        obtain ⟨X,s,⟨j,_,v⟩,f,r⟩ :=
          (show mms_pack_slots L ∅ G ((i,false)::l.map fun t => (t,false)) from p)
        exact ⟨X,s,⟨j,v⟩,f,ih _ r⟩
    exact h.miss (mo _ _ p)
  intro G bad
  obtain ⟨i,j,l,m,r,n,v⟩ := bad
  exact noHigh hl (fun _ _ g => g) G
    ⟨i,j,l,m,r,n,shrinkAccepted h.rule good _ v⟩

theorem singleTouch55 (h : Counter W C R) (low : Low W) (n : Roles a b c d e)
    (x : P W X [a,a,b,b]) (single : ∃ t, ∀ j, R c j X ↔ j = t)
    (bad : ¬ R c i X) : ∃ z, z ∈ C c i ∧ z ∈ X := by
  have m := testSingle h low n bad (Subset.refl X) x single
  obtain ⟨j,_,p⟩ := m 0
  obtain ⟨l,lj,q⟩ := m j
  by_contra! no
  apply MmsOrientation.intersect (h.rule c i) p q
  intro z zi f g
  have nz := no z zi
  exact disjoint_left.mp (h.hd d lj)
    (mem_inter.mp ((mem_union.mp g).resolve_left nz)).2
    (mem_inter.mp ((mem_union.mp f).resolve_left nz)).2

theorem hitOther55 (h : Counter W C R) (n : Roles a b c d e)
    (miss : ¬ R c k G) (sub : X ∪ Y ⊆ G) (xy : Disjoint X Y)
    (x : P W X [a,a,b,b]) (y : P W Y [a,a,b,b]) (ki : k ≠ i) : R c i (X ∪ Y) := by
  by_contra f
  have z := (one (outsideWin h miss)).join (one (outsideWin h f))
    (Disjoint.mono sdiff_subset sdiff_subset (h.hd c ki))
  have perm : ([0,0,1,1,0,0,1,1] : List I).Perm [0,0,0,0,1,1,1,1] := by decide
  have sq : Square W a b (X ∪ Y) := (x.join y xy).shuffle (perm.map ![a,b,c,d,e])
  exact no442 h n (P.join sq z
    (disjoint_union_right.mpr ⟨disjoint_sdiff.mono_left sub, disjoint_sdiff⟩))

theorem chooseBlock55 (h : Counter W C R) (no : Free55 W)
    (n : Roles a b c d e) (p : Block C R d e T) (q : Block C R d e U)
    (sub : T ∪ U ⊆ G) (tu : Disjoint T U) :
    Square W d e G ∨ Full C R d e T U ∨ Full C R e d U T := by
  by_cases sq : Square W d e G
  · exact .inl sq
  right
  by_contra! neg
  obtain ⟨bad,bad'⟩ := neg
  unfold Full at bad bad'
  push Not at bad bad'
  choose g hg using bad
  choose f hf using bad'
  obtain ⟨_,_,ad,ae,_,_,_,_,_,de⟩ := n
  apply no d e de
  apply tenFrom h tu.symm f g (fun i => initialBlock h (turnBlock q) _ _ (hf i))
    (fun j => initialBlock h p _ _ (hg j))
  intro i eq
  have z := hg (f i)
  rw [eq] at z
  exact sq (opposedBlock h p q sub tu z (hf i))

theorem guardedBlock55 (h : Counter W C R) (no : Free55 W) (low : Low W)
    (n : Roles a b c d e) (p : Block C R d e T) (q : Block C R d e U)
    (tu : Disjoint T U) (w : W c S) (gs : Disjoint G S) (sub : T ∪ U ⊆ G) :
    Square W d e (G ∪ S) := by
  rcases chooseBlock55 h no n p q sub tu with sq|l|r
  · exact P.up sq subset_union_left
  · exact guardedColumnBlock h low n p q tu w gs sub l
  exact reverseSquare (guardedColumnBlock h low (turnRoles n) (turnBlock q) (turnBlock p)
    tu.symm w gs ((union_comm U T).subset.trans sub) r)

theorem chooseSide55 (h : Counter W C R) (no : Free55 W)
    (n : Roles a b c d e) (p : P W T [a,b,c]) (q : P W U [a,b,c])
    (sub : T ∪ U ⊆ G) (tu : Disjoint T U) :
    Square W d e G ∨ Full C R d e T U ∨ Full C R e d U T := by
  by_cases sq : Square W d e G
  · exact .inl sq
  have sp : Spare W d e (univ \ G) := by
    intro S ds w
    apply sq
    apply P.up w
    intro z hz
    by_contra ng
    exact disjoint_left.mp ds (mem_sdiff.mpr ⟨mem_univ _,ng⟩) hz
  have nx : Disjoint (univ \ G) (T ∪ U) := sdiff_disjoint.mono_right sub
  right
  by_contra! neg
  have ten := opposed h n p q sp tu (nx.mono_right subset_union_left)
    (nx.mono_right subset_union_right) neg.1 neg.2
  obtain ⟨_,_,ad,ae,_,_,_,_,_,de⟩ := n
  exact no d e de ten

theorem testStock55 (h : Counter W C R) (no : Free55 W) (nf : Low W)
    (n : Roles a b c d e) (t : P W G [a,a,b,b,c,c]) (w : W c S) (gs : Disjoint G S)
    (cost : ∀ V ⊆ S, Square W d e (G ∪ V) → R c k (X ∪ V)) :
    Test R c k X S (C d) (C e) := by
  have perm : ([0,0,1,1,2,2] : List I).Perm [0,1,2,0,1,2] := by decide
  have z : P W G ([a,b,c] ++ [a,b,c]) := t.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,U,sub,tu,p,q⟩ := z.pieces
  rcases chooseSide55 h no n p q sub tu with sq|l|r
  · have base : R c k X := by simpa using cost ∅ (empty_subset _) (by simpa using sq)
    have all (D : I → Finset α) : Many R c k X S D := by
      intro i
      obtain ⟨j,ne⟩ := exists_ne i
      exact ⟨j,ne,(h.rule c k).1 _ _ subset_union_left base⟩
    exact ⟨.inl (all _),.inl ⟨all _,all _⟩⟩
  · exact testFullWide h nf n p q tu w gs sub cost l
  exact swapTest (testFullWide h nf (turnRoles n) q p tu.symm w gs
    ((union_comm U T).subset.trans sub) (fun V v t => cost V v (reverseSquare t)) r)

theorem twoTest55 (h : Counter W C R) (no : Free55 W) (low : Low W) (n : Roles a b c d e)
    (mn : ∀ H, Pivot W R c k H → (G \ C c k).card ≤ (H \ C c k).card)
    (miss : ¬ R c k G) (sub : X ∪ Y ⊆ G) (xy : Disjoint X Y)
    (x : P W X [a,a,b,b]) (_y : P W Y [a,a,b,b])
    (many : 3 ≤ (touch (Ordinary (C c) k) Y).card)
    (pair : ∃ u v, u ≠ v ∧ R c u Y ∧ R c v Y) :
    Test R c k X (C c k \ G) (C d) (C e) := by
  obtain ⟨u,v,uv,uy,vy⟩ := pair
  have ky : ¬ R c k Y := fun w => miss ((h.rule _ _).1 _ _ (subset_union_right.trans sub) w)
  have ku : k ≠ u := fun eq => ky (eq.symm ▸ uy)
  have kv : k ≠ v := fun eq => ky (eq.symm ▸ vy)
  let F := (C c u ∩ Y) ∪ (C c v ∩ Y)
  have fy : F ⊆ Y := union_subset inter_subset_right inter_subset_right
  have q : P W F [c,c] := (one (h.loc uy)).join (one (h.loc vy))
    (Disjoint.mono inter_subset_left inter_subset_left (h.hd c uv))
  have off : Disjoint (C c k) F := disjoint_union_right.mpr
    ⟨(h.hd c ku).mono_right inter_subset_left,(h.hd c kv).mono_right inter_subset_left⟩
  have inc : X ∪ F ⊆ G := (union_subset_union (Subset.refl X) fy).trans sub
  apply testStock55 h no low n (x.join q (xy.mono_right fy)) (outsideWin h miss)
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
  have le := mn _ ⟨d,e,a,b,swapABDE n,sq,bad⟩
  have back := (eq_of_subset_of_card_le
    (show (X ∪ F ∪ V) \ C c k ⊆ G \ C c k by
      intro z hz
      obtain ⟨q,nk⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨inc ((mem_union.mp q).resolve_right fun v =>
        nk (mem_sdiff.mp (vs v)).1),nk⟩) le).symm.subset
  obtain ⟨z,zy,zk,zu,zv⟩ := thirdGood h u v many
  have q := (mem_sdiff.mp (back (mem_sdiff.mpr ⟨sub (mem_union_right _ zy),zk⟩))).1
  have zf := (mem_union.mp ((mem_union.mp q).resolve_right fun v =>
    zk (mem_sdiff.mp (vs v)).1)).resolve_left (disjoint_left.mp xy.symm zy)
  exact (mem_union.mp zf).elim (fun g => zu (mem_inter.mp g).1) (fun g => zv (mem_inter.mp g).1)

theorem mixed55 (h : Counter W C R) (no : Free55 W) (low : Low W) (n : Roles a b c d e)
    (mn : ∀ H, Pivot W R c k H → (G \ C c k).card ≤ (H \ C c k).card)
    (miss : ¬ R c k G) (sub : X ∪ Y ⊆ G) (xy : Disjoint X Y)
    (x : P W X [a,a,b,b]) (y : P W Y [a,a,b,b])
    (single : ∃ t, ∀ i, R c i X ↔ i = t)
    (pair : ∃ u v, u ≠ v ∧ R c u Y ∧ R c v Y) : False := by
  obtain ⟨t,hit⟩ := single
  obtain ⟨u,v,uv,uy,vy⟩ := pair
  have tx := (hit t).mpr rfl
  have kx : ¬ R c k X := fun w => miss ((h.rule _ _).1 _ _ (subset_union_left.trans sub) w)
  have ky : ¬ R c k Y := fun w => miss ((h.rule _ _).1 _ _ (subset_union_right.trans sub) w)
  have kt : k ≠ t := fun eq => kx ((hit _).mpr eq)
  have ku : k ≠ u := fun eq => ky (eq.symm ▸ uy)
  have kv : k ≠ v := fun eq => ky (eq.symm ▸ vy)
  have nt : ¬ R c t Y := fun w => MmsOrientation.intersect (h.rule c t) tx w
    (fun _ _ a b => disjoint_left.mp xy a b)
  have tu : t ≠ u := fun eq => nt (eq.symm ▸ uy)
  have tv : t ≠ v := fun eq => nt (eq.symm ▸ vy)
  obtain ⟨f,_,kf,tf,uf,vf⟩ := missing kt ku kv tu tv uv
  have fx : ¬ R c f X := fun w => tf ((hit _).mp w).symm
  have fh := hitOther55 h n miss sub xy x y kf
  have ntouch : ¬ Disjoint (C c f) Y := by
    intro off
    apply fx
    apply (h.rule c f).1 _ _ _ ((mms_self_dual_local (h.rule c f) _).mpr fh)
    intro z hz
    obtain ⟨zf,zz⟩ := mem_inter.mp hz
    exact (mem_union.mp zz).resolve_right (disjoint_left.mp off zf)
  obtain ⟨z,zf,zy⟩ := not_disjoint_iff.mp ntouch
  have zk := disjoint_left.mp (h.hd c kf.symm) zf
  have zu := disjoint_left.mp (h.hd c uf.symm) zf
  have zv := disjoint_left.mp (h.hd c vf.symm) zf
  have perm : ([0,0,1,1] : List I).Perm [0,1,0,1] := by decide
  have raw : P W Y ([a,b] ++ [a,b]) := y.shuffle (perm.map ![a,b,c,d,e])
  have parts : ∃ T U, T ∪ U ⊆ Y ∧ Disjoint T U ∧ P W T [a,b] ∧ P W U [a,b] ∧ z ∉ T := by
    obtain ⟨T,U,s,o,p,q⟩ := raw.pieces
    by_cases a : z ∈ T
    · exact ⟨U,T,(union_comm U T).subset.trans s,o.symm,q,p,disjoint_left.mp o a⟩
    exact ⟨T,U,s,o,p,q,a⟩
  obtain ⟨T,U,s,o,p,q,zt⟩ := parts
  have r := formBlock h low n mn miss sub xy x p (subset_union_left.trans s) uv uy vy
    uf vf ku.symm kv.symm kf.symm kx zy zk zu zv (fun w => zt (mem_inter.mp w).2)
  have l := formBlock h low n mn miss sub xy x q (subset_union_right.trans s) uv uy vy
    ku.symm kv.symm uf vf kf fx zy zk zu zv (fun w => zk (mem_inter.mp w).1)
  let B := Y ∪ ((C c f ∩ X) ∪ (C c k ∩ X))
  have off : Disjoint (T ∪ (C c f ∩ X)) (U ∪ (C c k ∩ X)) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨o,xy.symm.mono (subset_union_left.trans s) inter_subset_right⟩,
       disjoint_union_right.mpr ⟨xy.mono inter_subset_right (subset_union_right.trans s),
         Disjoint.mono inter_subset_left inter_subset_left (h.hd c kf.symm)⟩⟩
  have bs : Disjoint B (C c t ∩ X) := disjoint_union_left.mpr
    ⟨xy.symm.mono_right inter_subset_right,disjoint_union_left.mpr
      ⟨Disjoint.mono inter_subset_left inter_subset_left (h.hd c tf.symm),
        Disjoint.mono inter_subset_left inter_subset_left (h.hd c kt)⟩⟩
  have sq := guardedBlock55 h no low n r l off (h.loc tx) bs
    (union_subset (union_subset ((subset_union_left.trans s).trans subset_union_left)
      (subset_union_left.trans subset_union_right))
    (union_subset ((subset_union_right.trans s).trans subset_union_left)
      (subset_union_right.trans subset_union_right)))
  obtain ⟨m,mu,mx⟩ := singleTouch55 h low n x (by exact ⟨t,hit⟩)
    (i := u) (fun r => tu ((hit u).mp r).symm)
  have mk := disjoint_left.mp (h.hd c ku.symm) mu
  have mf := disjoint_left.mp (h.hd c uf) mu
  have mt := disjoint_left.mp (h.hd c tu.symm) mu
  have inc : B ∪ (C c t ∩ X) ⊆ G := union_subset
    (union_subset (subset_union_right.trans sub)
      ((union_subset inter_subset_right inter_subset_right).trans (subset_union_left.trans sub)))
    (inter_subset_right.trans (subset_union_left.trans sub))
  have back := keepGood h n mn miss inc sq (sub (mem_union_left _ mx)) mk
  have q' := (mem_union.mp ((mem_union.mp back).resolve_right
    (fun g => mt (mem_inter.mp g).1))).resolve_left (disjoint_left.mp xy mx)
  exact (mem_union.mp q').elim (fun g => mf (mem_inter.mp g).1) (fun g => mk (mem_inter.mp g).1)

private def GridHits (R : I → I → Finset α → Prop) (c k : I) (X : Finset α) : Prop :=
  ∃ v w : I, v ≠ w ∧ v ≠ k ∧ w ≠ k ∧ R c v X ∧ R c w X

private def GridBound (R : I → I → Finset α → Prop) (c : I) (X : Finset α) : Prop :=
  ∀ u v : I, R c u X → R c v X → u = v

private def GridGood (C : I → I → Finset α) (R : I → I → Finset α → Prop)
    (c k : I) (X Y : Finset α) : Prop :=
  (touch (Ordinary (C c) k) (X ∪ Y)).card ≤ 3 ∧
    ∃ l : I, l ≠ k ∧ R c l X ∧ Disjoint (C c l) Y

private theorem gridTouch (h : Counter W C R) (ne : i ≠ k) (w : R c i X) :
    i ∈ touch (Ordinary (C c) k) X := by
  apply touched.mpr
  simp only [Ordinary,if_neg ne]
  intro off
  exact MmsOrientation.intersect (h.rule c i) w w
    (fun _ hc hx _ => disjoint_left.mp off hc hx)

private theorem gridBack (h : Counter W C R) (hits : GridHits R c k X)
    (tight : (touch (Ordinary (C c) k) X).card ≤ 2)
    (hi : i ∈ touch (Ordinary (C c) k) X) : R c i X := by
  obtain ⟨u,v,uv,uk,vk,hu,hv⟩ := hits
  have sub : ({u,v} : Finset I) ⊆ touch (Ordinary (C c) k) X :=
    insert_subset (gridTouch h uk hu) (singleton_subset_iff.mpr (gridTouch h vk hv))
  have eq := eq_of_subset_of_card_le sub (by rw [card_pair uv]; exact tight)
  rw [← eq] at hi
  rcases mem_insert.mp hi with ei|ei
  · rw [ei]
    exact hu
  rw [mem_singleton.mp ei]
  exact hv

private theorem gridDrop (h : Counter W C R) (w : R c i (X ∪ Y))
    (off : Disjoint (C c i) Y) : R c i X := by
  apply (h.rule c i).1 _ _ _ ((mms_self_dual_local (h.rule c i) _).mpr w)
  intro z hz
  obtain ⟨hc,hxy⟩ := mem_inter.mp hz
  exact (mem_union.mp hxy).resolve_right (disjoint_left.mp off hc)

-- At most one of two hits can avoid the second pure pair.
private theorem gridForce (h : Counter W C R) (hits : GridHits R c k (X ∪ Y))
    (only : GridBound R c X) :
    ∃ l ∈ touch (Ordinary (C c) k) Y, l ≠ k ∧ R c l (X ∪ Y) := by
  obtain ⟨u,v,uv,uk,vk,hu,hv⟩ := hits
  by_cases off : Disjoint (C c u) Y
  · refine ⟨v,touched.mpr ?_,vk,hv⟩
    simp only [Ordinary,if_neg vk]
    intro off'
    exact uv (only u v (gridDrop h hu off) (gridDrop h hv off'))
  · refine ⟨u,touched.mpr ?_,uk,hu⟩
    simpa only [Ordinary,if_neg uk] using off

-- P is common to the two tight regions. The hit of D ∪ Q that touches Q
-- is excluded from P ∪ S, hence its whole class avoids P ∪ S by tightness.
private theorem gridCorner (h : Counter W C R) (P D Q S : Finset α)
    (uq : GridBound R c Q) (ud : GridBound R c D)
    (pq : GridHits R c k (P ∪ Q)) (ps : GridHits R c k (P ∪ S))
    (dq : GridHits R c k (D ∪ Q))
    (denied : ∀ l, R c l (P ∪ S) → ¬ R c l (D ∪ Q))
    (tq : (touch (Ordinary (C c) k) (P ∪ Q)).card ≤ 2)
    (ts : (touch (Ordinary (C c) k) (P ∪ S)).card ≤ 2) :
    GridGood C R c k Q S := by
  let O := Ordinary (C c) k
  constructor
  · have qp : GridHits R c k (Q ∪ P) := by rw [union_comm]; exact pq
    obtain ⟨l,lp,_,_⟩ := gridForce h qp uq
    have meet : 1 ≤ (touch O (P ∪ Q) ∩ touch O (P ∪ S)).card :=
      card_pos.mpr ⟨l,mem_inter.mpr ⟨touch_up subset_union_left lp,touch_up subset_union_left lp⟩⟩
    have sub : touch O (Q ∪ S) ⊆ touch O (P ∪ Q) ∪ touch O (P ∪ S) := by
      intro i hi
      obtain ⟨z,zc,zs⟩ := not_disjoint_iff.mp (touched.mp hi)
      rcases mem_union.mp zs with q|s
      · exact mem_union_left _ (touched.mpr (not_disjoint_iff.mpr ⟨z,zc,mem_union_right _ q⟩))
      · exact mem_union_right _ (touched.mpr (not_disjoint_iff.mpr ⟨z,zc,mem_union_right _ s⟩))
    apply le_trans (card_le_card sub)
    have count := card_union_add_card_inter (touch O (P ∪ Q)) (touch O (P ∪ S))
    change (touch O (P ∪ Q)).card ≤ 2 at tq
    change (touch O (P ∪ S)).card ≤ 2 at ts
    omega
  · obtain ⟨l,lq,lk,win⟩ := gridForce h dq ud
    have off : Disjoint (C c l) (P ∪ S) := by
      by_contra no
      apply denied l _ win
      apply gridBack h ps ts
      exact touched.mpr (by simpa only [Ordinary,if_neg lk] using no)
    have w : R c l (P ∪ Q) := gridBack h pq tq (touch_up subset_union_right lq)
    rw [union_comm] at w
    exact ⟨l,lk,gridDrop h w (off.mono_right subset_union_left),off.mono_right subset_union_right⟩

-- Otherwise the same set of at most three labels would work for every
-- ordered pair of indices of this row.
private theorem gridBad (h : Counter W C R) (A : Fin 4 → Finset α)
    (ua : ∀ i j, i ≠ j → ∀ u v : I, R c u (A i ∪ A j) → R c v (A i ∪ A j) → u = v) :
    ∃ i j r s : Fin 4, ([i,j,r,s] : List (Fin 4)).Nodup ∧
      ¬ GridGood C R c k (A i ∪ A j) (A r ∪ A s) := by
  by_contra no
  have good (i j r s : Fin 4) (nd : [i,j,r,s].Nodup) :
      GridGood C R c k (A i ∪ A j) (A r ∪ A s) :=
    Classical.byContradiction fun bad => no ⟨i,j,r,s,nd,bad⟩
  let G := (A 0 ∪ A 1) ∪ (A 2 ∪ A 3)
  have sub (i : Fin 4) : A i ⊆ G := by
    fin_cases i
    · exact subset_union_left.trans subset_union_left
    · exact subset_union_right.trans subset_union_left
    · exact subset_union_left.trans subset_union_right
    · exact subset_union_right.trans subset_union_right
  refine mms_square_exclusive_pairs A (C c) (R c) (h.rule c)
    (touch (Ordinary (C c) k) G) (good 0 1 2 3 (by decide)).1
    (fun i j ne u _ v _ => ua i j ne u v) ?_
  intro i j ij
  have fill : ∀ i j : Fin 4, i ≠ j → ∃ r s : Fin 4, [i,j,r,s].Nodup := by decide
  obtain ⟨r,s,nd⟩ := fill i j ij
  obtain ⟨l,lk,win,off⟩ := (good i j r s nd).2
  refine ⟨l,touch_up (union_subset (sub i) (sub j)) (gridTouch h lk win),win,?_⟩
  intro t ti tj
  by_cases tr : t = r
  · subst t
    exact off.mono_right subset_union_left
  by_cases ts : t = s
  · subst t
    exact off.mono_right subset_union_right
  have big : [t,i,j,r,s].Nodup := List.nodup_cons.mpr ⟨by simp [ti,tj,tr,ts],nd⟩
  exfalso
  simpa using big.length_le_card

private def GridInfo (C : I → I → Finset α) (R : I → I → Finset α → Prop)
    (c k : I) (X Y : Finset α) : Prop :=
  GridHits R c k X ∧ (∀ l : I, R c l X → ¬ R c l Y) ∧
    ((touch (Ordinary (C c) k) X).card ≤ 2 ∨ (touch (Ordinary (C c) k) Y).card ≤ 2)

private theorem gridFour (h : Counter W C R) (P D Q S : Finset α)
    (up : GridBound R c P) (ud : GridBound R c D)
    (uq : GridBound R c Q) (us : GridBound R c S)
    (ba : ¬ GridGood C R c k P D) (bb : ¬ GridGood C R c k Q S)
    (f : GridInfo C R c k (P ∪ Q) (D ∪ S)) (g : GridInfo C R c k (D ∪ S) (P ∪ Q))
    (x : GridInfo C R c k (P ∪ S) (D ∪ Q)) (y : GridInfo C R c k (D ∪ Q) (P ∪ S)) :
    False := by
  obtain ⟨pq,_,t⟩ := f
  obtain ⟨ds,nds,_⟩ := g
  obtain ⟨ps,nps,v⟩ := x
  obtain ⟨dq,ndq,_⟩ := y
  rcases t with tpq|tds <;> rcases v with tps|tdq
  · exact bb (gridCorner h P D Q S uq ud pq ps dq nps tpq tps)
  · rw [union_comm P Q] at pq tpq
    rw [union_comm D Q] at dq ndq tdq
    rw [union_comm P S] at ps ndq
    exact ba (gridCorner h Q S P D up us pq dq ps ndq tpq tdq)
  · rw [union_comm P S] at ps tps
    rw [union_comm D S] at ds nds tds
    rw [union_comm P Q] at pq nds
    exact ba (gridCorner h S Q P D up uq ps ds pq nds tps tds)
  · exact bb (gridCorner h D P Q S uq up dq ds pq nds tdq tds)

theorem gridImpossible (h : Counter W C R) (A B : Fin 4 → Finset α)
    (ua : ∀ i j, i ≠ j → ∀ u v : I, R c u (A i ∪ A j) → R c v (A i ∪ A j) → u = v)
    (ub : ∀ i j, i ≠ j → ∀ u v : I, R c u (B i ∪ B j) → R c v (B i ∪ B j) → u = v)
    (split : ∀ i j r s p q t u : Fin 4, ([i,j,r,s] : List (Fin 4)).Nodup →
      ([p,q,t,u] : List (Fin 4)).Nodup →
      let X := (A i ∪ A j) ∪ (B p ∪ B q)
      let Y := (A r ∪ A s) ∪ (B t ∪ B u)
      (∃ v w : I, v ≠ w ∧ v ≠ k ∧ w ≠ k ∧ R c v X ∧ R c w X) ∧
      (∀ l : I, R c l X → ¬ R c l Y) ∧
      ((touch (Ordinary (C c) k) X).card ≤ 2 ∨
       (touch (Ordinary (C c) k) Y).card ≤ 2)) : False := by
  obtain ⟨i,j,r,s,ha,ba⟩ := gridBad (k:=k) h A ua
  obtain ⟨p,q,t,u,hb,bb⟩ := gridBad (k:=k) h B ub
  have ha' : [r,s,i,j].Nodup := (List.nodup_append_comm (l₁:=[i,j]) (l₂:=[r,s])).mp ha
  have hb' : [t,u,p,q].Nodup := (List.nodup_append_comm (l₁:=[p,q]) (l₂:=[t,u])).mp hb
  have ne {i j r s : Fin 4} (nd : [i,j,r,s].Nodup) : i ≠ j :=
    fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
  exact gridFour h (A i ∪ A j) (A r ∪ A s) (B p ∪ B q) (B t ∪ B u)
    (ua i j (ne ha)) (ua r s (ne ha')) (ub p q (ne hb)) (ub t u (ne hb')) ba bb
    (split i j r s p q t u ha hb) (split r s i j t u p q ha' hb')
    (split i j r s t u p q ha hb') (split r s i j p q t u ha' hb)

theorem divide55 {A : Fin 4 → Finset α}
    (w : ∀ i, W a (A i)) (off : Pairwise fun i j => Disjoint (A i) (A j))
    {i j r s : Fin 4} (nd : [i,j,r,s].Nodup) :
    P W (A i ∪ A j) [a,a] ∧ P W (A r ∪ A s) [a,a] ∧
      Disjoint (A i ∪ A j) (A r ∪ A s) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at nd
  obtain ⟨⟨ij,ir,is'⟩,⟨jr,js⟩,rs⟩ := nd
  exact ⟨(one (w _)).join (one (w _)) (off ij), (one (w _)).join (one (w _)) (off rs.1),
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨off ir,off is'⟩,
      disjoint_union_right.mpr ⟨off jr,off js⟩⟩⟩

theorem uniquePure55 (h : Counter W C R) (low : Low W) (n : Roles a b c d e)
    (miss : ¬ R c k G) (sub : X ∪ Y ⊆ G) (xy : Disjoint X Y)
    (y : P W Y [b,b,b,b]) {A : Fin 4 → Finset α} (w : ∀ i, W a (A i))
    (small : ∀ i, A i ⊆ X) (off : Pairwise fun i j => Disjoint (A i) (A j))
    (i j : Fin 4) (ij : i ≠ j) (u v : I)
    (hit : R c u (A i ∪ A j)) (hit' : R c v (A i ∪ A j)) : u = v := by
  by_contra uv
  have extend : ∀ i j : Fin 4, i ≠ j → ∃ r s : Fin 4, [i,j,r,s].Nodup := by decide
  obtain ⟨r,s,nd⟩ := extend i j ij
  obtain ⟨_,pair,away⟩ := divide55 w off nd
  have ax := union_subset (small i) (small j)
  have bx := union_subset (small r) (small s)
  have ag := ax.trans (subset_union_left.trans sub)
  have bg := bx.trans (subset_union_left.trans sub)
  have yg := subset_union_right.trans sub
  let F := (C c u ∩ (A i ∪ A j)) ∪ (C c v ∩ (A i ∪ A j))
  let Z := C c k \ G
  have fs : F ⊆ A i ∪ A j := union_subset inter_subset_right inter_subset_right
  have ff : P W F [c,c] := (one (h.loc hit)).join (one (h.loc hit'))
    (Disjoint.mono inter_subset_left inter_subset_left (h.hd c uv))
  have tri : P W (F ∪ Z) [c,c,c] := ff.join (one (outsideWin h miss))
    (disjoint_sdiff.mono_left (fs.trans ag))
  have yd : Disjoint Y (F ∪ Z) :=
    disjoint_union_right.mpr ⟨xy.symm.mono_right (fs.trans ax), disjoint_sdiff.mono_left yg⟩
  have sep : Disjoint (Y ∪ (F ∪ Z)) (A r ∪ A s) := disjoint_union_left.mpr
    ⟨xy.symm.mono_right bx,disjoint_union_left.mpr ⟨away.mono_left fs,sdiff_disjoint.mono_right bg⟩⟩
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles b c a d e := ⟨bc,ab.symm,bd,be,ac.symm,cd,ce,ad,ae,de⟩
  obtain ⟨H,_,p⟩ := down432 h n' ((y.join tri yd).join pair sep)
  exact low H p

theorem tightSplit55 (h : Counter W C R) (no : Free55 W) (low : Low W)
    (n : Roles a b c d e) (mn : ∀ H, Pivot W R c k H → (G \ C c k).card ≤ (H \ C c k).card)
    (miss : ¬ R c k G) (sub : X ∪ Y ⊆ G) (xy : Disjoint X Y)
    (x : P W X [a,a,b,b]) (y : P W Y [a,a,b,b]) :
    (∃ v w : I, v ≠ w ∧ v ≠ k ∧ w ≠ k ∧ R c v X ∧ R c w X) ∧
      (∀ l : I, R c l X → ¬ R c l Y) ∧
      ((touch (Ordinary (C c) k) X).card ≤ 2 ∨
       (touch (Ordinary (C c) k) Y).card ≤ 2) := by
  have rev := (union_comm Y X).subset.trans sub
  have xg := subset_union_left.trans sub
  have yg := subset_union_right.trans sub
  rcases oneOrTwo h low n x with px|lx <;> rcases oneOrTwo h low n y with py|ly
  · have nk (i : I) (w : R c i X) : i ≠ k := by
      rintro rfl
      exact miss ((h.rule _ _).1 _ _ xg w)
    refine ⟨?_,fun l u v => MmsOrientation.intersect (h.rule c l) u v
      (fun _ _ r s => disjoint_left.mp xy r s),?_⟩
    · obtain ⟨v,w,vw,hv,hw⟩ := px
      exact ⟨v,w,vw,nk v hv,nk w hw,hv,hw⟩
    by_contra! both
    exact clash h xy (disjoint_sdiff.mono_left xg) (disjoint_sdiff.mono_left yg)
      (twoTest55 h no low n mn miss sub xy x y both.2 py)
      (twoTest55 h no low n mn miss rev xy.symm y x both.1 px)
  · exact (mixed55 h no low n mn miss rev xy.symm y x ly px).elim
  · exact (mixed55 h no low n mn miss sub xy x y lx py).elim
  obtain ⟨i,_,p⟩ := testSingle h low n miss xg x lx 0
  obtain ⟨j,ji,q⟩ := testSingle h low n miss yg y ly i
  exfalso
  apply MmsOrientation.intersect (h.rule c k) p q
  intro z _ f g
  rcases mem_union.mp f with u|u <;> rcases mem_union.mp g with v|v
  · exact disjoint_left.mp xy u v
  · exact (mem_sdiff.mp (mem_inter.mp v).1).2 (xg u)
  · exact (mem_sdiff.mp (mem_inter.mp u).1).2 (yg v)
  exact disjoint_left.mp (h.hd d ji) (mem_inter.mp v).2 (mem_inter.mp u).2

theorem noPivot55 (h : Counter W C R) (no : Free55 W) (low : Low W)
    (init : Pivot W R c k G) : False := by
  obtain ⟨H,hh,lo⟩ := exists_min_image ((univ : Finset (Finset α)).filter (Pivot W R c k))
    (fun s => (s \ C c k).card) ⟨G,mem_filter.mpr ⟨mem_univ _,init⟩⟩
  have mn := fun J (q : Pivot W R c k J) => lo J (mem_filter.mpr ⟨mem_univ _,q⟩)
  obtain ⟨a,b,d,e,n,sq,miss⟩ := (mem_filter.mp hh).2
  have raw : P W H ([a,a,a,a] ++ [b,b,b,b]) := sq
  obtain ⟨X,Y,sub,xy,x,y⟩ := raw.pieces
  obtain ⟨A,wa,sa,oa⟩ := reps.mp (show P W X (List.replicate 4 a) from x)
  obtain ⟨B,wb,sb,ob⟩ := reps.mp (show P W Y (List.replicate 4 b) from y)
  have n' : Roles b a c d e := by
    obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
    exact ⟨ab.symm,bc,bd,be,ac,ad,ae,cd,ce,de⟩
  apply gridImpossible (c := c) (k := k) h A B
    (uniquePure55 h low n miss sub xy y wa sa oa)
    (uniquePure55 h low n' miss ((union_comm Y X).subset.trans sub) xy.symm x wb sb ob)
  intro i j r s p q t u nd ne
  obtain ⟨a1,a2,aa⟩ := divide55 wa oa nd
  obtain ⟨b1,b2,bb⟩ := divide55 wb ob ne
  have a3 := union_subset (sa i) (sa j)
  have a4 := union_subset (sa r) (sa s)
  have b3 := union_subset (sb p) (sb q)
  have b4 := union_subset (sb t) (sb u)
  exact tightSplit55 h no low n mn miss
    ((union_subset (union_subset_union a3 b3) (union_subset_union a4 b4)).trans sub)
    (disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨aa,xy.mono a3 b4⟩,
      disjoint_union_right.mpr ⟨xy.symm.mono b3 a4,bb⟩⟩)
    (a1.join b1 (xy.mono a3 b3)) (a2.join b2 (xy.mono a4 b4))

theorem excludeExtra55 (h : Counter (Accepts R) C R) (no : Free55 (Accepts R))
    (ab : a ≠ b) (p : Extra (Accepts R) a b) : False := by
  have low : Low (Accepts R) := lowAccepted55 h
  obtain ⟨c,ca,cb,w⟩ := p
  have fill : ∀ a b c : Fin 5, ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d := by decide
  obtain ⟨d,ad,bd,cd⟩ := fill a b c
  obtain ⟨e,_,ae,be,ce,de⟩ := missing ab ca.symm ad cb.symm bd cd
  have raw : P (Accepts R) univ ([a,a,a,a,b,b,b,b] ++ [c]) := w
  obtain ⟨X,Y,_,xy,sq,z⟩ := raw.pieces
  obtain ⟨S,sy,⟨k,hit⟩,_,_⟩ := (show mms_pack_slots (Accepts R) ∅ Y [(c,false)] from z)
  have miss : ¬ R c k X := fun u => MmsOrientation.intersect (h.rule c k) u hit
    (fun _ _ g v => disjoint_left.mp xy g (sy v))
  exact noPivot55 h no low (G := X) (c := c) (k := k)
    ⟨a,b,d,e,⟨ab,ca.symm,ad,ae,cb.symm,bd,be,cd,ce,de⟩,sq,miss⟩

theorem reachTen55 (h : Counter (Accepts R) C R) : ∃ a b, a ≠ b ∧ Ten (Accepts R) a b := by
  by_contra! no
  have n : Roles 0 1 2 3 4 := by unfold Roles; decide
  have sq := squareOf222 h (switchRows n) (get222 h (switchRows n))
  rcases eitherExtra h n sq with x|x
  · exact excludeExtra55 h no (by decide) x
  exact excludeExtra55 h no (by decide) x

end
end MmsSpares

open MmsSpares MmsNext MmsGuard MmsCube Finset in

theorem mms_five_or_five_five {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun t => (t,false)) ∨
    ∃ a b : Fin 5, a ≠ b ∧
      mms_pack_slots W ∅ Finset.univ ([a,a,a,a,a,b,b,b,b,b].map fun t => (t,false)) := by
  by_cases r : P (Accepts R) univ [0,1,2,3,4]
  · exact .inl (shrinkAccepted hr ok _ r)
  have h : Counter (Accepts R) C R := ⟨hd,hr,fun _ j _ _ w => ⟨j,w⟩,r⟩
  obtain ⟨i,j,ij,p⟩ := reachTen55 h
  exact .inr ⟨i,j,ij,shrinkAccepted hr ok [i,i,i,i,i,j,j,j,j,j] p⟩
