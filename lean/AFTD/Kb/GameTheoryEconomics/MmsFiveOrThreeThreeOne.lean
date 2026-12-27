import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsProjectedThreeSingletons
import AFTD.Kb.GameTheoryEconomics.MmsTightThreeTwoOneOne
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualFull
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots

/-!
# mms_five_or_three_three_one

Topic: fair_division   Node: 0d02d1e6e700

Provenance: helper lemma. OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/three_three_one.md. The first step uses mms_tight_three_two_one_one to exclude 521.

Five rows partition a finite set into five classes each with monotone self-dual rules on individual classes. A win is an accepted subset of a single class. There are pairwise disjoint wins for the five rows or there are seven pairwise disjoint wins for three distinct rows with multiplicities 3,3,1.
-/

namespace MmsSafe
open Finset MmsNext
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α]
    {W : I → Finset α → Prop} {C : I → I → Finset α} {V : I → I → Finset α → Prop}
    {a b c d e t i j : I} {S T G U : Finset α}

def row (C : I → I → Finset α) (V : I → I → Finset α → Prop)
    (e a t : I) (J : Finset I) := V e t (J.biUnion (C a))

def Hit (C : I → I → Finset α) (V : I → I → Finset α → Prop) (e a t : I) :=
  ∃ j, row C V a e j {t}

def Dedicated (C : I → I → Finset α) (V : I → I → Finset α → Prop) (e a t : I) :=
  (∀ J, row C V e a t J ↔ 3 ≤ J.card) ∧ ∀ b, b ≠ e → b ≠ a → ∃ j, row C V e b t {j}

def Twice (C : I → I → Finset α) (V : I → I → Finset α → Prop) (e a i j : I) :=
  ∃ x y, x ≠ y ∧ row C V a e x {i,j} ∧ row C V a e y {i,j}

def Defects (C : I → I → Finset α) (V : I → I → Finset α → Prop) :=
  ∀ e a, e ≠ a → ∀ i j, i ≠ j → ¬ Twice C V e a i j →
    ∃ t, (t = i ∨ t = j) ∧ Dedicated C V e a t

structure Stuck (W : I → Finset α → Prop) (C : I → I → Finset α)
    (V : I → I → Finset α → Prop) : Prop where
  base : MmsNext.Bad W C
  sd : ∀ i j, mms_self_dual (C i j) (V i j)
  win : ∀ i S, W i S ↔ ∃ t, S ⊆ C i t ∧ V i t S

theorem Stuck.localWin (h : Stuck W C V) (w : V i t S) : W i (C i t ∩ S) :=
  (h.win _ _).mpr ⟨_,inter_subset_left,(mms_self_dual_local (h.sd _ _) _).mpr w⟩

theorem Stuck.whole (h : Stuck W C V) (i t : I) : W i (C i t) :=
  (h.win _ _).mpr ⟨_,Subset.rfl,(mms_self_dual_full (h.sd _ _)).2.1⟩

theorem Stuck.no44 (h : Stuck W C V) (ab : a ≠ b) (p : P W S [a,a,a,a,b,b,b,b]) : False := by
  obtain ⟨d,ad,bd⟩ := (show ∀ a b : I, ∃ d, a ≠ d ∧ b ≠ d by decide) a b
  have perm : ([0,0,0,0,1,1,1,1] : List I).Perm [0,0,0,1,1,1,1,0] := by decide
  have q : P W S ([a,a,a,b] ++ [b,b,b,a]) := p.shuffle (perm.map ![a,b,b,b,b])
  obtain ⟨X,Y,_,off,x,y⟩ := q.pieces
  obtain ⟨L,l,f,_⟩ := h.base.three ab ad bd x
  obtain ⟨M,m,g,_⟩ := h.base.three ab.symm bd ad y
  have u : Disjoint L M := disjoint_left.mpr fun t lt mt =>
    h.base.simple d t _ _ inter_subset_left inter_subset_left (f t lt) (g t mt)
      (off.mono inter_subset_right inter_subset_right)
  have v := card_le_univ (L ∪ M)
  rw [card_union_of_disjoint u,l,m,Fintype.card_fin] at v
  omega

end
end MmsSafe
namespace MmsSafe
open Finset MmsNext
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α]
    {W : I → Finset α → Prop} {C : I → I → Finset α} {V : I → I → Finset α → Prop}
    {a e i : I} {J : Finset I} {x : α}

-- A good in class i can occur in a union of classes of that row only
-- when the index set includes i.
theorem Stuck.gridMember (h : Stuck W C V) (u : x ∈ C a i)
    (v : x ∈ J.biUnion (C a)) : i ∈ J := by
  obtain ⟨j,hj,w⟩ := mem_biUnion.mp v
  by_contra no
  have ij : i ≠ j := fun eq => no (eq.symm ▸ hj)
  exact disjoint_left.mp ((h.base.cut a).1 ij) u w

theorem Stuck.gridRule (h : Stuck W C V) (e a t : I) :
    mms_self_dual univ (row C V e a t) := by
  constructor
  · intro J K sub w
    exact (h.sd e t).1 _ _ (biUnion_subset_biUnion_of_subset_left (C a) sub) w
  intro J
  have split : C e t \ J.biUnion (C a) = C e t ∩ ((univ \ J).biUnion (C a)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨u,v⟩ := mem_sdiff.mp hx
      obtain ⟨j,w⟩ := h.base.cov a x
      have out : j ∉ J := fun hj => v (mem_biUnion.mpr ⟨j,hj,w⟩)
      exact mem_inter.mpr ⟨u,mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,out⟩,w⟩⟩
    intro hx
    obtain ⟨u,v⟩ := mem_inter.mp hx
    obtain ⟨j,hj,w⟩ := mem_biUnion.mp v
    exact mem_sdiff.mpr ⟨u,fun z => (mem_sdiff.mp hj).2 (h.gridMember w z)⟩
  change V e t (J.biUnion (C a)) ↔ ¬ V e t ((univ \ J).biUnion (C a))
  rw [(h.sd e t).2 (J.biUnion (C a)),split,mms_self_dual_local (h.sd e t)]

def gridGoods (C : I → I → Finset α) (e a : I) (F : I → Finset I) : Finset α :=
  univ.biUnion fun i => C e i ∩ (F i).biUnion (C a)

theorem Stuck.gridFour (h : Stuck W C V) (e a u : I) (F : I → Finset I)
    (w : ∀ i, i ≠ u → row C V e a i (F i)) :
    P W (gridGoods C e a F) (List.replicate 4 e) := by
  have num : ((univ : Finset I).erase u).card = 4 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  unfold gridGoods
  apply MmsNext.reps.mpr
  refine MmsDouble.pick (fun i => C e i ∩ (F i).biUnion (C a)) num.ge ?_ ?_ ?_
  · exact fun _ _ ne => Disjoint.mono inter_subset_left inter_subset_left ((h.base.cut e).1 ne)
  · exact fun i hi => h.localWin (w i (mem_erase.mp hi).1)
  exact fun i _ => subset_biUnion_of_mem (fun j => C e j ∩ (F j).biUnion (C a)) (mem_univ i)

theorem Stuck.gridOff (h : Stuck W C V) (e a : I) (F G : I → Finset I)
    (off : ∀ i j, j ∈ F i → i ∉ G j) :
    Disjoint (gridGoods C e a F) (gridGoods C a e G) := by
  unfold gridGoods
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨i,_,u⟩ := mem_biUnion.mp hx
  obtain ⟨j,_,v⟩ := mem_biUnion.mp hy
  obtain ⟨xi,xf⟩ := mem_inter.mp u
  obtain ⟨xj,xg⟩ := mem_inter.mp v
  exact off i j (h.gridMember xj xf) (h.gridMember xi xg)

theorem Stuck.many (h : Stuck W C V) (defects : Defects C V) :
    ∀ e a, e ≠ a → ∃ x y z : I, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      Hit C V e a x ∧ Hit C V e a y ∧ Hit C V e a z := by
  intro e a ea
  refine mms_projected_three_singletons (row C V e a) (row C V a e)
    (h.gridRule e a) (h.gridRule a e) ?_ ?_
  · intro R S order i j ij
    rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · by_cases two : Twice C V e a i j
      · exact Or.inl two
      obtain ⟨t,ht,w⟩ := defects e a ea i j ij two
      exact Or.inr ⟨t,ht,w.1⟩
    · by_cases two : Twice C V a e i j
      · exact Or.inl two
      obtain ⟨t,ht,w⟩ := defects a e ea.symm i j ij two
      exact Or.inr ⟨t,ht,w.1⟩
  · rintro ⟨u,v,F,G,w,z,off⟩
    have p := h.gridFour e a u F w
    have q := h.gridFour a e v G z
    exact h.no44 ea (p.join q (h.gridOff e a F G off))

end
end MmsSafe
namespace MmsSafe
open Finset MmsNext
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α]
    {W : I → Finset α → Prop} {C : I → I → Finset α} {V : I → I → Finset α → Prop}
    {a b c d e t i j : I} {S T G U X Y Z H : Finset α}

def D (a b c d e : I) :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e

theorem D.perm (n : D a b c d e) : [a,b,c,d,e].Perm ([0,1,2,3,4] : List I) := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  exact pairwiseOrder ab ac ad ae bc bd be cd ce de

theorem Stuck.recognize (h : Stuck W C V) (u : S ⊆ C a t) (w : W a S) : V a t S := by
  obtain ⟨j,s,v⟩ := (h.win _ _).mp w
  by_cases e : j = t
  · exact e ▸ v
  obtain ⟨x,hx⟩ := h.base.some w
  exact (disjoint_left.mp ((h.base.cut a).1 e) (s hx) (u hx)).elim

theorem Stuck.force (h : Stuck W C V) (n : D a b c d e) (p : P W S [a,b,c,d]) (i : I) :
    V e i S := by
  apply (mms_self_dual_local (h.sd _ _) S).mp
  exact h.recognize inter_subset_left (h.base.fill p n.perm _)

theorem Stuck.no521 (h : Stuck W C V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : P W S [a,a,a,a,a,b,b,c]) : False :=
  MmsNext.contradiction h.base ⟨_,_,_,ab,ac,bc,p.up (subset_univ _)⟩

theorem Stuck.no331 (h : Stuck W C V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : P W S [a,a,a,b,b,b,c]) : False :=
  h.base.miss331 a b c ab ac bc (p.up (subset_univ _))

def idx (V : I → I → Finset α → Prop) (a : I) (X : Finset α) :=
  univ.filter fun t => V a t X

omit [DecidableEq α] in
@[simp] theorem idx_mem : t ∈ idx V a X ↔ V a t X := by simp [idx]


theorem Stuck.take (h : Stuck W C V) {n : ℕ} {J : Finset I} (size : n ≤ J.card)
    (v : ∀ i ∈ J, V a i S) : P W (J.biUnion (C a) ∩ S) (List.replicate n a) := by
  apply reps.mpr
  apply MmsDouble.pick (fun t => C a t ∩ S) size
    (fun _ _ u => Disjoint.mono inter_subset_left inter_subset_left ((h.base.cut a).1 u))
    (fun i u => h.localWin (v i u))
  exact fun _ u => inter_subset_inter (subset_biUnion_of_mem _ u) (Subset.refl _)

theorem Stuck.rank (h : Stuck W C V) {n : ℕ} (k : n ≤ (idx V a S).card) :
    P W S (List.replicate n a) :=
  (h.take k (fun _ w => idx_mem.mp w)).up inter_subset_right

theorem Stuck.flip (h : Stuck W C V) (a : I) (X : Finset α) :
    (idx V a X).card + (idx V a (univ \ X)).card = 5 := by
  have e : idx V a (univ \ X) = univ \ idx V a X := by
    ext t
    simp only [mem_sdiff,idx_mem,mem_univ,true_and]
    have f := (h.sd a t).2 X
    have eq : C a t ∩ (univ \ X) = C a t \ X := by ext; simp
    rw [← mms_self_dual_local (h.sd _ _) (univ \ X),eq,f,not_not]
  have u := card_le_univ (idx V a X)
  rw [e,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  rw [Fintype.card_fin] at u
  omega

theorem Stuck.avoid (h : Stuck W C V) {n : ℕ} (v : W a S)
    (k : n+1 ≤ (idx V a X).card) :
    ∃ T ⊆ X, Disjoint S T ∧ P W T (List.replicate n a) := by
  obtain ⟨t,sub,_⟩ := (h.win _ _).mp v
  let J := (idx V a X).erase t
  have le : n ≤ J.card := by
    have u : (idx V a X).card - 1 ≤ J.card := pred_card_le_card_erase
    omega
  exact ⟨_,inter_subset_right,Disjoint.mono sub inter_subset_left
    ((disjoint_biUnion_right _ _ _).mpr fun _ q => (h.base.cut a).1 (mem_erase.mp q).1.symm),
    h.take le (fun _ w => idx_mem.mp (mem_erase.mp w).2)⟩


theorem Stuck.addReserve (h : Stuck W C V) (e t : I)
    (p : P W X [c,c]) (safe : Disjoint S (C e t)) (off : Disjoint S X) :
    P W (univ \ S) [c,e] := by
  obtain ⟨A,u,v,_,B,k,l,_⟩ := (show mms_pack_slots W ∅ X [(c,false),(c,false)] from p)
  have left (A : Finset α) (s : A ⊆ X) (w : W c A) (H : Finset α) (r : H ⊆ C e t)
      (z : W e H) (d : Disjoint A H) : P W (univ \ S) [c,e] := by
    refine ((one w).join (one z) d).up ?_
    exact subset_sdiff.mpr ⟨subset_univ _,
      disjoint_union_left.mpr ⟨off.symm.mono_left s,safe.symm.mono_left r⟩⟩
  rcases (h.base.cut e).2 t A with z|z
  · exact left B (k.trans sdiff_subset) l _ inter_subset_left z
      ((disjoint_sdiff.symm.mono_left k).mono_right inter_subset_right)
  exact left A u v _ sdiff_subset z disjoint_sdiff

theorem Stuck.four (h : Stuck W C V) (n : D a b c d e)
    (p : P W S [a,b,c]) (safe : Disjoint S (C e t)) : P W S [d,d,d,d] := by
  have l : 4 ≤ (idx V d S).card := by
    by_contra! low
    have k := h.flip d S
    have q : P W (univ \ S) [d,d] := h.rank (show 2 ≤ (idx V d (univ \ S)).card by omega)
    have r := h.addReserve e t q safe disjoint_sdiff
    exact h.base.miss (((p.join r disjoint_sdiff).shuffle n.perm).up (subset_univ _))
  exact h.rank l

theorem Stuck.major (h : Stuck W C V) (ab : a ≠ b) (ae : a ≠ e) (be : b ≠ e)
    (p : P W S [b,b,b]) (safe : Disjoint S (C e t))
    (w : ∀ i, V a i X) (off : Disjoint S X) :
    ∀ J, row C V e a t J ↔ 3 ≤ J.card := by
  have high (J : Finset I) (k : 3 ≤ J.card) : row C V e a t J := by
    by_contra bad
    have win := not_not.mp (mt ((h.sd e t).2 (J.biUnion (C a))).mpr bad)
    have q : P W (J.biUnion (C a) ∩ X) [a,a,a] := h.take k fun i _ => w i
    have r : W e (C e t \ J.biUnion (C a)) := (h.win _ _).mpr ⟨_,sdiff_subset,win⟩
    exact h.no331 ab ae be ((q.join p (off.symm.mono_left inter_subset_right)).join
      (one r) (disjoint_union_left.mpr ⟨disjoint_sdiff.mono_left inter_subset_left,
        safe.mono_right sdiff_subset⟩))
  intro J
  refine ⟨fun u => ?_,high J⟩
  by_contra! k
  apply ((h.gridRule e a t).2 J).mp u
  apply high
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

theorem Stuck.five (h : Stuck W C V) (w : ∀ i, V a i S) {n : ℕ} (k : n ≤ 5) :
    P W S (List.replicate n a) :=
  (h.take (show n ≤ (univ : Finset I).card by simpa [I] using k) (fun i _ => w i)).up
    inter_subset_right

theorem Stuck.permit (h : Stuck W C V) (n : D a b c d e)
    (p : P W S [a,b,c]) (safe : Disjoint S (C e t)) (i : I) (bad : ¬ V d i S) :
    row C V e d t {i} := by
  by_contra miss
  have r : ¬ V e t (C d i) := by simpa [row] using miss
  have u : V e t (C e t \ C d i) := not_not.mp (mt ((h.sd e t).2 _).mpr r)
  have q := h.force (show D a b c e d from by unfold D at *; grind)
    (p.join (one ((h.win e _).mpr ⟨t,sdiff_subset,u⟩)) (safe.mono_right sdiff_subset)) i
  apply bad
  apply (mms_self_dual_local (h.sd _ _) _).mp
  have eq : C d i ∩ (S ∪ (C e t \ C d i)) = C d i ∩ S := by ext; simp; tauto
  rw [← eq]
  exact (mms_self_dual_local (h.sd _ _) _).mpr q

end
end MmsSafe
namespace MmsSafe
open Finset MmsNext
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α]
    {W : I → Finset α → Prop} {C : I → I → Finset α} {V : I → I → Finset α → Prop}
    {a b c d e t i j : I} {S T G U X Y Z H : Finset α}

theorem Stuck.safe411 (h : Stuck W C V) (n : D a b c d e)
    (p : P W S [a,a,a,a,b,c]) (safe : Disjoint S (C e t)) : False := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  obtain ⟨Y,X,sub,off,pY,pX⟩ := P.pieces (l := [a,a,a]) (r := [a,b,c]) p
  have sy := safe.mono_left (subset_union_left.trans sub)
  have sx := safe.mono_left (subset_union_right.trans sub)
  have ne := show D a b c e d from ⟨ab,ac,ae,ad,bc,be,bd,ce,cd,de.symm⟩
  have v := h.force ne (pX.join (one (h.whole e t)) sx)
  have maj := h.major ad.symm de ae pY sy v (disjoint_union_right.mpr ⟨off,sy⟩)
  have f (i) : V d i X := by
    by_contra no
    have u := (maj {i}).mp (h.permit (show D a b c d e from ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩)
      pX sx i no)
    simp at u
  have fresh : P W X [d,d,d] := h.five f (show 3 ≤ 5 by decide)
  exact h.no331 ad ae de ((pY.join fresh off).join (one (h.whole e t)) (safe.mono_left sub))

theorem Stuck.safe221 (h : Stuck W C V) (n : D a b c d e)
    (p : P W S [a,a,b,b,c]) (safe : Disjoint S (C e t)) : False := by
  have q : P W S ([a,b,c] ++ [a,b]) := p.shuffle (by rw [List.perm_iff_count]; intro u; simp only [List.cons_append,List.nil_append,List.count_cons]; ac_rfl)
  obtain ⟨X,Y,sub,off,x,y⟩ := q.pieces
  have u := h.four n x (safe.mono_left (subset_union_left.trans sub))
  exact h.safe411 (show D d a b c e from by unfold D at *; grind) (u.join y off) (safe.mono_left sub)

theorem Stuck.inside (h : Stuck W C V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : P W S [a,a,b]) : ∃ Z ⊆ S, W c Z := by
  have k := h.flip c S
  by_cases u : 0 < (idx V c S).card
  · obtain ⟨t,v⟩ := card_pos.mp u
    exact ⟨_,inter_subset_right,h.localWin (idx_mem.mp v)⟩
  have v : 5 ≤ (idx V c (univ \ S)).card := by omega
  exact (h.no521 ac.symm bc.symm ab ((h.rank v).join p disjoint_sdiff.symm)).elim

theorem Stuck.safe42 (h : Stuck W C V) (n : D a b c d e)
    (p : P W S [a,a,a,a,b,b]) (safe : Disjoint S (C e t)) : False := by
  have q : P W S ([a,a,b] ++ [a,a,b]) := p.shuffle (by rw [List.perm_iff_count]; intro u; simp only [List.cons_append,List.nil_append,List.count_cons]; ac_rfl)
  obtain ⟨X,Y,sub,off,x,y⟩ := q.pieces
  have ab : a ≠ b := by unfold D at n; grind
  have ac : a ≠ c := by unfold D at n; grind
  have bc : b ≠ c := by unfold D at n; grind
  obtain ⟨Z,zy,z⟩ := h.inside ab ac bc y
  have k : 3+1 ≤ (idx V c (univ \ X)).card := by
    have u := h.flip c X
    by_contra! bad
    have v : P W X [c,c] := h.rank (show 2 ≤ (idx V c X).card by omega)
    exact h.safe221 (show D c a b d e from by unfold D at *; grind) (v.join y off) (safe.mono_left sub)
  obtain ⟨T,tx,zt,v⟩ := h.avoid z k
  have l : P W X ([a,b] ++ [a]) := x.shuffle (by rw [List.perm_iff_count]; intro u; simp only [List.cons_append,List.nil_append,List.count_cons]; ac_rfl)
  obtain ⟨H,G,hg,hg',r,s⟩ := l.pieces
  have hz := off.mono (subset_union_left.trans hg) zy
  have gz := off.mono (subset_union_right.trans hg) zy
  have hgx : H ∪ Z ⊆ S :=
    (union_subset_union (subset_union_left.trans hg) zy).trans sub
  have four := h.four n (r.join (one z) hz) (safe.mono_left hgx)
  obtain ⟨U,R,ur,_,u,_⟩ := P.pieces (l := [d,d,d]) (r := [d]) four
  have xt : Disjoint X T := disjoint_sdiff.mono_right tx
  have ht := xt.mono_left (subset_union_left.trans hg)
  have gt := xt.mono_left (subset_union_right.trans hg)
  have ut := (disjoint_union_left.mpr ⟨ht,zt⟩).mono_left (subset_union_left.trans ur)
  have ug := (disjoint_union_left.mpr ⟨hg',gz.symm⟩).mono_left (subset_union_left.trans ur)
  exact h.no331 (show d ≠ c by unfold D at n; grind) (show d ≠ a by unfold D at n; grind)
    ac.symm ((u.join v ut).join s (disjoint_union_left.mpr ⟨ug,gt.symm⟩))

theorem Stuck.safe311 (h : Stuck W C V) (n : D a b c d e)
    (p : P W S [a,a,a,b,c]) (safe : Disjoint S (C e t)) : False := by
  have q : P W S ([a,b,c] ++ [a,a]) := p.shuffle (by rw [List.perm_iff_count]; intro u; simp only [List.cons_append,List.nil_append,List.count_cons]; ac_rfl)
  obtain ⟨X,Y,sub,off,x,y⟩ := q.pieces
  have u := h.four n x (safe.mono_left (subset_union_left.trans sub))
  exact h.safe42 (show D d a b c e from by unfold D at *; grind) (u.join y off) (safe.mono_left sub)

end
end MmsSafe
namespace MmsSafe
open Finset MmsNext
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α]
    {W : I → Finset α → Prop} {C : I → I → Finset α} {V : I → I → Finset α → Prop}
    {a b c d e t i j : I} {S T G U X Y Z H : Finset α}

theorem Stuck.witness (h : Stuck W C V) (n : D a b c d e)
    (x : P W X [a,b,b]) (y : P W Y [a,b])
    (off : Disjoint X Y) (safe : Disjoint (X ∪ Y) (C e t)) :
    ∃ U ⊆ Y, W c U := by
  by_cases pos : 0 < (idx V c Y).card
  · obtain ⟨t,v⟩ := card_pos.mp pos
    exact ⟨_,inter_subset_right,h.localWin (idx_mem.mp v)⟩
  have bx : P W X [b,b,a] := x.shuffle (by rw [List.perm_iff_count]; intro u; simp only [List.count_cons]; ac_rfl)
  obtain ⟨Z,zx,z⟩ := h.inside (show b ≠ a by unfold D at n; grind)
    (show b ≠ c by unfold D at n; grind) (show a ≠ c by unfold D at n; grind) bx
  have size : 4+1 ≤ (idx V c (univ \ Y)).card := by
    have := h.flip c Y
    omega
  obtain ⟨T,ty,zt,p⟩ := h.avoid z size
  have yz := off.symm.mono_right zx
  have u := h.four n (y.join (one z) yz) (safe.mono_left
    (union_subset subset_union_right (zx.trans subset_union_left)))
  exact (h.no44 (show d ≠ c by unfold D at n; grind)
    (u.join p (disjoint_union_left.mpr ⟨disjoint_sdiff.mono_right ty,zt⟩))).elim

theorem Stuck.safe32 (h : Stuck W C V) (n : D a b c d e)
    (p : P W S [a,a,b,b,b]) (safe : Disjoint S (C e t)) :
    (∀ J, row C V e a t J ↔ 3 ≤ J.card) ∧ ∃ j, row C V e d t {j} := by
  have pp : P W S ([a,b,b] ++ [a,b]) := p.shuffle (by rw [List.perm_iff_count]; intro u; simp only [List.cons_append,List.nil_append,List.count_cons]; ac_rfl)
  obtain ⟨H,Y,sub,hy,r,y⟩ := pp.pieces
  have sh := safe.mono_left (subset_union_left.trans sub)
  obtain ⟨U,uy,u⟩ := h.witness n r y hy (safe.mono_left sub)
  have size : 2+1 ≤ (idx V c (univ \ H)).card := by
    have := h.flip c H
    by_contra! bad
    have q : P W H [c,c,c] := h.rank (show 3 ≤ (idx V c H).card by omega)
    exact h.safe311 (show D c a b d e from by unfold D at *; grind) (q.join y hy) (safe.mono_left sub)
  obtain ⟨T,th,ut,v⟩ := h.avoid u size
  obtain ⟨X,Z,hx,xz,x,z⟩ := P.pieces (l := [a,b]) (r := [b]) r
  have xh := subset_union_left.trans hx
  have zh := subset_union_right.trans hx
  have xu := hy.mono xh uy
  have zu := hy.mono zh uy
  have qt := disjoint_sdiff.mono_right th
  have xt := qt.mono_left xh
  have zt := qt.mono_left zh
  have sx := safe.mono_left ((union_subset_union xh uy).trans sub)
  have sz := sh.mono_left zh
  have uz := disjoint_union_left.mpr ⟨xz,zu.symm⟩
  have tt := disjoint_union_left.mpr ⟨xt,ut⟩
  have abc : P W (X ∪ U) [a,b,c] := x.join (one u) xu
  constructor
  · have f := h.four n abc sx
    obtain ⟨L,R,lr,off,l,w⟩ := P.pieces (l := [d,d,d]) (r := [d]) f
    have incl := union_subset_union lr (Subset.refl Z)
    have protect := (disjoint_union_left.mpr ⟨sx,sz⟩).mono_left incl
    have free := (disjoint_union_left.mpr ⟨tt,zt⟩).mono_left incl
    have reserve := h.addReserve e t v protect free
    have rz := uz.mono_left (subset_union_right.trans lr)
    have lz := uz.mono_left (subset_union_left.trans lr)
    have n' : D d b c e a := by unfold D at *; grind
    have dj : Disjoint (R ∪ Z) (univ \ (L ∪ R ∪ Z)) :=
      disjoint_sdiff.mono_left (union_subset_union subset_union_right (Subset.refl _))
    have all := h.force n' ((w.join z rz).join reserve dj)
    have ds : Disjoint L ((R ∪ Z) ∪ (univ \ (L ∪ R ∪ Z))) :=
      disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨off,lz⟩,
        disjoint_sdiff.mono_left (subset_union_left.trans subset_union_left)⟩
    exact h.major (show a ≠ d by unfold D at n; grind) (show a ≠ e by unfold D at n; grind)
      (show d ≠ e by unfold D at n; grind) l (sx.mono_left (subset_union_left.trans lr)) all ds
  by_contra! no
  have q : ∀ j, V d j (X ∪ U) := fun j => not_not.mp (mt (h.permit n abc sx j) (no j))
  have five : P W (X ∪ U) [d,d,d,d,d] := h.five q (show 5 ≤ 5 by decide)
  exact h.no521 (show d ≠ c by unfold D at n; grind) (show d ≠ b by unfold D at n; grind)
    (show c ≠ b by unfold D at n; grind)
    ((five.join v tt).join z (disjoint_union_left.mpr ⟨uz,zt.symm⟩))

end
end MmsSafe
namespace MmsSafe
open Finset MmsNext
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α]
    {W : I → Finset α → Prop} {C : I → I → Finset α} {V : I → I → Finset α → Prop}
    {a b c d e t i j : I} {S T G U X Y Z H : Finset α}

def Ready (W : I → Finset α → Prop) (C : I → I → Finset α) (e a b t : I) :=
  ∃ S, P W S [a,a,b,b,b] ∧ Disjoint S (C e t)

theorem Stuck.split (h : Stuck W C V) (ij : i ≠ j) (no : ¬ Twice C V e a i j)
    (b : I) : Ready W C e a b i ∨ Ready W C e a b j := by
  let M := ({i,j} : Finset I).biUnion (C e)
  have four : 4 ≤ (idx V a (univ \ M)).card := by
    have k := h.flip a M
    by_contra! low
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < (idx V a M).card by omega)
    exact no ⟨x,y,xy,idx_mem.mp hx,idx_mem.mp hy⟩
  have pack : P W (univ \ M) ([a,a] ++ [a,a]) := h.rank four
  obtain ⟨X,Y,sub,off,x,y⟩ := pack.pieces
  have sep := (subset_sdiff.mp sub).2
  have xi : Disjoint X (C e i) := sep.mono subset_union_left
    (subset_biUnion_of_mem _ (by simp))
  have xj : Disjoint X (C e j) := sep.mono subset_union_left
    (subset_biUnion_of_mem _ (by simp))
  have yi : Disjoint Y (C e i) := sep.mono subset_union_right
    (subset_biUnion_of_mem _ (by simp))
  have yj : Disjoint Y (C e j) := sep.mono subset_union_right
    (subset_biUnion_of_mem _ (by simp))
  let L := X ∪ C e i
  have k := h.flip b L
  by_cases high : 3 ≤ (idx V b L).card
  · right
    have q : P W L [b,b,b] := h.rank high
    exact ⟨_,y.join q (disjoint_union_right.mpr ⟨off.symm,yi⟩),
      disjoint_union_left.mpr ⟨yj,disjoint_union_left.mpr ⟨xj,(h.base.cut e).1 ij⟩⟩⟩
  left
  have q : P W (univ \ L) [b,b,b] := h.rank (show 3 ≤ (idx V b (univ \ L)).card by omega)
  exact ⟨_,x.join q (disjoint_sdiff.mono_left subset_union_left),
    disjoint_union_left.mpr ⟨xi,disjoint_sdiff.symm.mono_right subset_union_right⟩⟩

theorem Stuck.pair (h : Stuck W C V) (n : D a b c d e)
    (u : Ready W C e a b t) (v : Ready W C e a c t) : Dedicated C V e a t := by
  obtain ⟨S,p,s⟩ := u
  obtain ⟨T,q,r⟩ := v
  refine ⟨(h.safe32 n p s).1,?_⟩
  intro k ke ka
  by_cases kb : k = b
  · subst k
    exact (h.safe32 (show D a c d b e from by unfold D at *; grind) q r).2
  have ab : a ≠ b := by unfold D at n; grind
  have ae : a ≠ e := by unfold D at n; grind
  have be : b ≠ e := by unfold D at n; grind
  obtain ⟨j,_,aj,bj,kj,ej⟩ := missing ab ka.symm ae (Ne.symm kb) be ke
  exact (h.safe32 (show D a b j k e from by unfold D at *; grind) p s).2

theorem Stuck.defects (h : Stuck W C V) : Defects C V := by
  intro e a ea i j ij no
  obtain ⟨b,ab,eb⟩ := (show ∀ a e : I, ∃ b, a ≠ b ∧ e ≠ b by decide) a e
  obtain ⟨c,ac,ec,bc⟩ := (show ∀ a e b : I, ∃ c, a ≠ c ∧ e ≠ c ∧ b ≠ c by decide) a e b
  obtain ⟨d,_,ad,bd,cd,ed⟩ := missing ab ac ea.symm bc eb.symm ec.symm
  have n : D a b c d e := ⟨ab,ac,ad,ea.symm,bc,bd,eb.symm,cd,ec.symm,ed.symm⟩
  have r : D a b d c e := by unfold D at *; grind
  have s : D a c d b e := by unfold D at *; grind
  rcases h.split ij no b with bi|bj <;> rcases h.split ij no c with ci|cj
  · exact ⟨i,.inl rfl,h.pair n bi ci⟩
  · rcases h.split ij no d with di|dj
    · exact ⟨i,.inl rfl,h.pair r bi di⟩
    exact ⟨j,.inr rfl,h.pair s cj dj⟩
  · rcases h.split ij no d with di|dj
    · exact ⟨i,.inl rfl,h.pair s ci di⟩
    exact ⟨j,.inr rfl,h.pair r bj dj⟩
  exact ⟨j,.inr rfl,h.pair n bj cj⟩

end
end MmsSafe
namespace MmsSafe
open Finset MmsNext
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α]
    {W : I → Finset α → Prop} {C : I → I → Finset α} {V : I → I → Finset α → Prop}
    {a b c d e t i j x y z : I}

namespace SafeEnd

-- Any predicate holding at three positions holds somewhere off two given ones.
theorem away {Q : I → Prop}
    (many : ∃ x y z : I, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Q x ∧ Q y ∧ Q z)
    (i j : I) : ∃ t, t ≠ i ∧ t ≠ j ∧ Q t := by
  obtain ⟨x,y,z,xy,xz,yz,hx,hy,hz⟩ := many
  have hc : ({x,y,z} : Finset I).card = 3 := card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩
  have hl := card_insert_le i ({j} : Finset I)
  rw [card_singleton] at hl
  obtain ⟨t,ht,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset I).card < ({x,y,z} : Finset I).card by omega)
  simp only [mem_insert,mem_singleton,not_or] at hn
  refine ⟨t,hn.1,hn.2,?_⟩
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hz

omit [Fintype α] in
theorem differentTargets (eb : e ≠ b) (ab : a ≠ b)
    (ha : Dedicated C V e a i) (hb : Dedicated C V e b j) : i ≠ j := by
  rintro rfl
  obtain ⟨k,w⟩ := ha.2 b eb.symm ab.symm
  have bad := (hb.1 {k}).mp w
  simp at bad

-- One of these three rows must win twice in the two unused classes.
theorem available (defects : Defects C V) (ij : i ≠ j) :
    Twice C V 4 0 i j ∨ Twice C V 4 1 i j ∨ Twice C V 4 3 i j := by
  by_cases a0 : Twice C V 4 0 i j
  · exact Or.inl a0
  by_cases a1 : Twice C V 4 1 i j
  · exact Or.inr (Or.inl a1)
  right; right
  by_contra a3
  obtain ⟨u,hu,du⟩ := defects 4 0 (by decide) i j ij a0
  obtain ⟨v,hv,dv⟩ := defects 4 1 (by decide) i j ij a1
  obtain ⟨w,hw,dw⟩ := defects 4 3 (by decide) i j ij a3
  have uv : u ≠ v := differentTargets (by decide) (by decide) du dv
  have uw : u ≠ w := differentTargets (by decide) (by decide) du dw
  have vw : v ≠ w := differentTargets (by decide) (by decide) dv dw
  obtain ⟨t,nt,mt,ht⟩ := away (Q := fun t => t = i ∨ t = j)
    ⟨u,v,w,uv,uw,vw,hu,hv,hw⟩ i j
  exact ht.elim nt mt

theorem atHit (h : Stuck W C V) (w : Hit C V e a t) : P W (C e t) [a] := by
  obtain ⟨k,hk⟩ := w
  have ok : V a k (C e t) := by simpa only [row,singleton_biUnion] using hk
  exact (one (h.localWin ok)).up inter_subset_right

theorem atPair (h : Stuck W C V) (w : Twice C V e a i j) :
    P W (C e i ∪ C e j) [a,e] := by
  obtain ⟨x,y,xy,hx,hy⟩ := w
  let U := C e i ∪ C e j
  have vx : V a x U := by simpa only [U,row,biUnion_insert,singleton_biUnion] using hx
  have vy : V a y U := by simpa only [U,row,biUnion_insert,singleton_biUnion] using hy
  have off : Disjoint (C a x ∩ U) (C a y ∩ U) :=
    Disjoint.mono inter_subset_left inter_subset_left ((h.base.cut a).1 xy)
  rcases (h.base.cut e).2 i (C a x ∩ U) with q | q
  · exact ((one (h.localWin vy)).join (one q) (off.symm.mono_right inter_subset_right)).up
      (union_subset inter_subset_right (inter_subset_left.trans subset_union_left))
  exact ((one (h.localWin vx)).join (one q) disjoint_sdiff).up
    (union_subset inter_subset_right (sdiff_subset.trans subset_union_left))

theorem tripleHits (h : Stuck W C V) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : Hit C V 4 a x) (hy : Hit C V 4 b y) (hz : Hit C V 4 c z) :
    P W (C 4 x ∪ C 4 y ∪ C 4 z) [a,b,c] :=
  ((atHit h hx).join (atHit h hy) ((h.base.cut 4).1 xy)).join (atHit h hz)
    (disjoint_union_left.mpr ⟨(h.base.cut 4).1 xz,(h.base.cut 4).1 yz⟩)

theorem spare (h : Stuck W C V) (xt : x ≠ t) (yt : y ≠ t) (zt : z ≠ t) :
    Disjoint (C 4 x ∪ C 4 y ∪ C 4 z) (C 4 t) :=
  disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨(h.base.cut 4).1 xt,(h.base.cut 4).1 yt⟩,(h.base.cut 4).1 zt⟩

theorem confined (h : Stuck W C V) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : Hit C V 4 0 x) (hy : Hit C V 4 1 y) (hz : Hit C V 4 2 z)
    (ht : Hit C V 4 3 t) : t = x ∨ t = y ∨ t = z := by
  by_contra! out
  obtain ⟨u,_,xu,yu,zu,tu⟩ := missing xy xz out.1.symm yz out.2.1.symm out.2.2.symm
  have p := (tripleHits h xy xz yz hx hy hz).join (atHit h ht)
    (spare h out.1.symm out.2.1.symm out.2.2.symm)
  exact h.base.miss ((p.join (one (h.whole 4 u))
    (disjoint_union_left.mpr ⟨spare h xu yu zu,(h.base.cut 4).1 tu⟩)).up (subset_univ _))

theorem close (h : Stuck W C V) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ni : i ∉ ({x,y,z} : Finset I)) (nj : j ∉ ({x,y,z} : Finset I))
    (hx : Hit C V 4 a x) (hy : Hit C V 4 b y) (hz : Hit C V 4 c z)
    (p : Twice C V 4 d i j) (perm : [a,b,c,d,4].Perm ([0,1,2,3,4] : List I)) :
    False := by
  have off (k : I) (hk : k ∉ ({x,y,z} : Finset I)) :
      Disjoint (C 4 x ∪ C 4 y ∪ C 4 z) (C 4 k) := by
    simp only [mem_insert,mem_singleton,not_or] at hk
    exact spare h (Ne.symm hk.1) (Ne.symm hk.2.1) (Ne.symm hk.2.2)
  have packing : P W ((C 4 x ∪ C 4 y ∪ C 4 z) ∪ (C 4 i ∪ C 4 j)) [a,b,c,d,4] :=
    (tripleHits h xy xz yz hx hy hz).join (atPair h p) (disjoint_union_right.mpr ⟨off i ni,off j nj⟩)
  exact h.base.miss ((packing.shuffle perm).up (subset_univ _))

end SafeEnd

theorem endgame (h : Stuck W C V) (defects : Defects C V)
    (many : ∀ e a, e ≠ a → ∃ x y z : I, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      Hit C V e a x ∧ Hit C V e a y ∧ Hit C V e a z) : False := by
  obtain ⟨x,_,_,hx⟩ := SafeEnd.away (Q := Hit C V 4 0) (many 4 0 (by decide)) 0 0
  obtain ⟨y,yx,_,hy⟩ := SafeEnd.away (Q := Hit C V 4 1) (many 4 1 (by decide)) x x
  obtain ⟨z,zx,zy,hz⟩ := SafeEnd.away (Q := Hit C V 4 2) (many 4 2 (by decide)) x y
  -- Row 3 can replace either of the first two rows at its chosen position.
  have inside := fun {t : I} (ht : Hit C V 4 3 t) =>
    SafeEnd.confined h yx.symm zx.symm zy.symm hx hy hz ht
  have rx : Hit C V 4 3 x := by
    obtain ⟨t,ty,tz,ht⟩ := SafeEnd.away (Q := Hit C V 4 3) (many 4 3 (by decide)) y z
    have tx := (inside ht).resolve_right (fun g => g.elim ty tz)
    exact tx ▸ ht
  have ry : Hit C V 4 3 y := by
    obtain ⟨t,tx,tz,ht⟩ := SafeEnd.away (Q := Hit C V 4 3) (many 4 3 (by decide)) x z
    have ty := ((inside ht).resolve_left tx).resolve_right tz
    exact ty ▸ ht
  let S : Finset I := {x,y,z}
  have hc : S.card = 3 := card_eq_three.mpr ⟨x,y,z,yx.symm,zx.symm,zy.symm,rfl⟩
  have twoLeft : (univ \ S).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _),hc]
    simp [I]
  obtain ⟨i,j,ij,eq⟩ := card_eq_two.mp twoLeft
  have ni := (mem_sdiff.mp (show i ∈ univ \ S by rw [eq]; simp)).2
  have nj := (mem_sdiff.mp (show j ∈ univ \ S by rw [eq]; simp)).2
  rcases SafeEnd.available defects ij with p | p | p
  · exact SafeEnd.close h yx.symm zx.symm zy.symm ni nj rx hy hz p (by decide)
  · exact SafeEnd.close h yx.symm zx.symm zy.symm ni nj hx ry hz p (by decide)
  · exact SafeEnd.close h yx.symm zx.symm zy.symm ni nj hx hy hz p (by decide)

end
end MmsSafe

theorem mms_five_or_three_three_one {m : ℕ}
    {C : Fin 5 → Fin 5 → Finset (Fin m)} {R : Fin 5 → Fin 5 → Finset (Fin m) → Prop}
    (hc : ∀ i, Pairwise (fun j k => Disjoint (C i j) (C i k)))
    (cov : ∀ i x, ∃ j, x ∈ C i j)
    (hr : ∀ i j, mms_self_dual (C i j) (R i j)) :
    let W := fun i S => ∃ j, S ⊆ C i j ∧ R i j S
    mms_pack_slots W ∅ Finset.univ [(0,false),(1,false),(2,false),(3,false),(4,false)] ∨
    ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      mms_pack_slots W ∅ Finset.univ ([i,i,i,j,j,j,k].map fun x => (x,false)) := by
  classical
  intro W
  have h : mms_cut_blocks W C := by
    refine fun i => ⟨hc i,fun j S => ?_⟩
    by_cases he : R i j (C i j \ S)
    · exact Or.inr ⟨j,Finset.sdiff_subset,he⟩
    · exact Or.inl ⟨j,Finset.inter_subset_left,
        (mms_self_dual_local (hr i j) S).mpr (((hr i j).2 S).mpr he)⟩
  have own (i j S) (hS : S ⊆ C i j) (hw : W i S) : R i j S := by
    obtain ⟨k,hk,he⟩ := hw
    by_cases hne : j = k
    · exact hne ▸ he
    have hd : Disjoint S S := Disjoint.mono hS hk (hc i hne)
    have hz : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun _ hx => Finset.disjoint_left.mp hd hx hx)
    subst S
    exact ((mms_self_dual_full (hr i k)).1 he).elim
  have empty (i) : ¬ W i ∅ := by
    rintro ⟨j,_,w⟩
    exact (mms_self_dual_full (hr i j)).1 w
  have simple (i j S T) (hS : S ⊆ C i j) (hT : T ⊆ C i j)
      (hw : W i S) (hv : W i T) (hd : Disjoint S T) : False := by
    apply ((hr i j).2 S).mp (own i j S hS hw)
    exact (hr i j).1 T _ (fun _ hx => Finset.mem_sdiff.mpr
      ⟨hT hx,Finset.disjoint_left.mp hd.symm hx⟩) (own i j T hT hv)
  by_contra no
  have h0 : MmsSafe.Stuck W C R := ⟨⟨h,empty,cov,simple,fun w => no (.inl w),
    fun i j k ij ik jk w => no (.inr ⟨i,j,k,ij,ik,jk,w⟩)⟩,hr,fun _ _ => Iff.rfl⟩
  exact MmsSafe.endgame h0 h0.defects (h0.many h0.defects)
