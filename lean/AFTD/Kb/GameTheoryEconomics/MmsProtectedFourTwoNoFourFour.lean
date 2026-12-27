import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsTightThreeTwoOneOne
import AFTD.Kb.GameTheoryEconomics.MmsFourForcesTwoLabels
import AFTD.Kb.GameTheoryEconomics.MmsProtectedMixedPairTransfer
import AFTD.Kb.GameTheoryEconomics.MmsProtectedTwoTwoOne
import AFTD.Kb.GameTheoryEconomics.MmsTightFourThreeOneOne
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota

/-!
# mms_protected_four_two_no_four_four

Topic: fair_division   Node: 6a1dd20af02a

Provenance: helper lemma. OP-4106, IN-2920. Step toward subadditive_half_mms_five. Compare arXiv:2612.31277 §4 and arXiv:2502.05141. See state/campaigns/subadditive_half_mms_five/four_by_four.md and session2.md.

Five rows each partition a finite ground set into five classes. Each rejects the empty set, every win is contained in a class, wins within a class intersect and each split of a class has a winning side. Assume no two distinct rows can receive four disjoint wins each simultaneously. Suppose disjoint wins of multiplicities 4,2 or 3,1,1 on distinct rows fit outside one whole class of a further row. Then there are disjoint wins for all five rows or disjoint wins of multiplicities 2,2,2,1 on four distinct rows.
-/

namespace MmsShield
open Finset MmsNext MmsGuard MmsDouble MmsRotate
open scoped Classical

variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {c : I} [Fintype α]

theorem noSpread (h : Blocked W C)
    (f : Fin 4 → Finset α) (g : Fin 2 → Finset α)
    (fd : ∀ ⦃i j⦄, i ≠ j → Disjoint (f i) (f j))
    (gd : ∀ ⦃i j⦄, i ≠ j → Disjoint (g i) (g j))
    (fg : ∀ i j, Disjoint (f i) (g j))
    (fn : ∀ i, (f i).Nonempty) (gn : ∀ i, (g i).Nonempty)
    (all : ∀ i j, (∃ Y ⊆ f i ∪ g j, W c Y) → ∃ k, f i ∪ g j ⊆ C c k ∧ W c (f i ∪ g j))
    (move : ∀ i j i' j', i ≠ i' → j ≠ j' → W c (f i ∪ g j) → ∃ Y ⊆ f i' ∪ g j', W c Y)
    (simple : ∀ i j X Y, X ⊆ C i j → Y ⊆ C i j → W i X → W i Y → Disjoint X Y → False)
    (i : Fin 4) (j : Fin 2) : ¬ ∃ Y ⊆ f i ∪ g j, W c Y := by
  intro seed
  have rows : ∀ a : Fin 4, ∃ b d : Fin 4, a ≠ b ∧ a ≠ d ∧ b ≠ d := by decide
  have cols : ∀ a : Fin 2, ∃ b : Fin 2, a ≠ b := by decide
  obtain ⟨k,l,ik,il,kl⟩ := rows i
  obtain ⟨t,jt⟩ := cols j
  obtain ⟨A,sA,wA⟩ := all i j seed
  obtain ⟨B,sB,wB⟩ := all k t (move i j k t ik jt wA)
  obtain ⟨D,sD,_⟩ := all l t (move i j l t il jt wA)
  obtain ⟨E,sE,_⟩ := all l j (move k t l j kl jt.symm wB)
  have agree {p q : I} {X : Finset α} (nx : X.Nonempty)
      (u : X ⊆ C c p) (v : X ⊆ C c q) : p = q := by
    obtain ⟨x,hx⟩ := nx
    by_contra pq
    exact disjoint_left.mp ((h.cut c).1 pq) (u hx) (v hx)
  have ae : A = E := agree (gn j) (subset_union_right.trans sA) (subset_union_right.trans sE)
  have ed : E = D := agree (fn l) (subset_union_left.trans sE) (subset_union_left.trans sD)
  have db : D = B := agree (gn t) (subset_union_right.trans sD) (subset_union_right.trans sB)
  rw [ae,ed,db] at sA
  exact simple c B _ _ sA sB wA wB
    (disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨fd ik,fg i t⟩,
      disjoint_union_right.mpr ⟨(fg k j).symm,gd jt⟩⟩)

end MmsShield


namespace MmsShield
open Finset MmsNext MmsGuard MmsDouble MmsRotate
open scoped Classical
noncomputable section

variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {a b c d e t : I} {S T G X Y : Finset α}

def Target (W : I → Finset α → Prop) (e : I) (G : Finset α) :=
  ∃ a b c d, Roles a b c d e ∧ P W G [a,a,a,a,b,b]

def Small (W : I → Finset α → Prop) (e : I) (G : Finset α) :=
  ∀ H ⊆ G, Target W e H → G ⊆ H

variable [Fintype α]
structure Rigid (W : I → Finset α → Prop) (C : I → I → Finset α) : Prop extends Blocked W C where
  cov : ∀ i x, ∃ j, x ∈ C i j
  loc : ∀ i S, W i S → ∃ j, S ⊆ C i j
  simple : ∀ i j X Y, X ⊆ C i j → Y ⊆ C i j → W i X → W i Y → Disjoint X Y → False
  no44 : ∀ i j, i ≠ j → ¬ P W univ [i,i,i,i,j,j,j,j]

theorem Rigid.move (h : Rigid W C) (n : Roles a b c d e)
    (safe : Disjoint (S ∪ X) (C e t)) (off : Disjoint S X)
    (p : P W S [a,b]) (q : W c X) : ∃ Y ⊆ S, W c Y := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  exact mms_protected_mixed_pair_transfer h.cut h.ne h.cov h.loc h.simple h.no44 a b c d e t
    ab ac ad ae bc bd be cd ce de h.miss S X safe off p q

theorem Rigid.no3311 (h : Rigid W C) (n : Roles a b c d e)
    (p : P W G [a,a,a,b,c,c,c,e]) : False := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have perm : ([0,0,0,1,2,2,2,4] : List I).Perm [0,1,2,4,0,0,2,2] := by decide
  have r : P W G ([a,b,c,e] ++ [a,a,c,c]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨X,Y,_,off,x,y⟩ := r.pieces
  have w (i) : W d (C d i ∩ X) := by
    rcases (h.cut d).2 i X with win|win
    · exact win
    exact (h.miss (((x.join (one win) disjoint_sdiff).shuffle
      (pairwiseOrder ab ac ae ad bc be bd ce cd de.symm)).up (subset_univ _))).elim
  have fresh : P W X (List.replicate 5 d) := reps.mpr
    ⟨fun i => C d i ∩ X,w,fun _ => inter_subset_right,
      fun _ _ g => Disjoint.mono inter_subset_left inter_subset_left ((h.cut d).1 g)⟩
  have all : P W (Y ∪ X) ([a,a,c,c,d] ++ [d,d,d,d]) := y.join fresh off.symm
  obtain ⟨U,V,_,sep,u,v⟩ := all.pieces
  obtain ⟨_,_,_,four⟩ := h.toBlocked.four ac ad ab cd bc.symm bd.symm u
  exact h.no44 b d bd ((four.join v (sep.mono_left inter_subset_right)).up (subset_univ _))

theorem from311 (h : Blocked W C) (n : Roles a b c d e)
    (safe : Disjoint G (C e t)) (p : P W G [a,a,a,b,c]) : Target W e G := by
  have perm : ([0,0,0,1,2] : List I).Perm [0,1,2,0,0] := by decide
  have r : P W G ([a,b,c] ++ [a,a]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨X,Y,sub,off,x,y⟩ := r.pieces
  have z := triple h n (safe.mono_left (subset_union_left.trans sub)) x
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  exact ⟨d,a,b,c,⟨ad.symm,bd.symm,cd.symm,de,ab,ac,ae,bc,be,ce⟩,(z.join y off).up sub⟩

theorem exhaust (h : Rigid W C) (n : Roles a b c d e)
    (safe : Disjoint G (C e t)) (mn : Small W e G)
    (sub : T ∪ S ⊆ G) (off : Disjoint T S) (p : P W T [a,a,a,b])
    (z : ∃ Y ⊆ S, W c Y) : ∃ k, S ⊆ C c k ∧ W c S := by
  obtain ⟨Y,u,w⟩ := z
  have sy := (union_subset_union (Subset.refl T) u).trans sub
  have back := mn (T ∪ Y) sy (from311 h.toBlocked n (safe.mono_left sy)
    (p.join (one w) (off.mono_right u)))
  have eq : S = Y := Subset.antisymm (fun _ hx =>
    (mem_union.mp (back (sub (mem_union_right _ hx)))).resolve_left
      (disjoint_left.mp off.symm hx)) u
  subst Y
  obtain ⟨k,hk⟩ := h.loc _ _ w
  exact ⟨k,hk,w⟩

omit [Fintype α] in
theorem remainder {m r : ℕ} {f : Fin m → Finset α} (num : m = r+1)
    (fw : ∀ i, W a (f i)) (fs : ∀ i, f i ⊆ S)
    (fd : Pairwise fun i j => Disjoint (f i) (f j)) (i : Fin m) :
    ∃ R ⊆ S, Disjoint R (f i) ∧ P W R (List.replicate r a) := by
  let L := univ.erase i
  have sz : r ≤ L.card := by
    unfold L
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    omega
  exact ⟨L.biUnion f,biUnion_subset.mpr fun k _ => fs k,
    (disjoint_biUnion_left _ _ _).mpr fun _ hk => fd (mem_erase.mp hk).1,
    reps.mpr (subfamily fw fd sz)⟩

theorem cells (h : Rigid W C) (n : Roles a b c d e)
    (safe : Disjoint G (C e t)) (mn : Small W e G) (p : P W G [a,a,a,a,b,b]) :
    ∃ S T, T ∪ S ⊆ G ∧ Disjoint T S ∧ P W T [a,a,a,b] ∧ P W S [a,b] ∧
      ¬ ∃ Y ⊆ S, W c Y := by
  have all : P W G (List.replicate 4 a ++ List.replicate 2 b) := p
  obtain ⟨A,B,sub,off,left,right⟩ := all.pieces
  obtain ⟨f,fw,fs,fd⟩ := reps.mp left
  obtain ⟨g,gw,gs,gd⟩ := reps.mp right
  have fg (i j) := off.mono (fs i) (gs j)
  have keep (i j) := (union_subset_union (fs i) (gs j)).trans sub
  have pair (i j) : P W (f i ∪ g j) [a,b] := (one (fw i)).join (one (gw j)) (fg i j)
  have rest (i j) : ∃ T, T ∪ (f i ∪ g j) ⊆ G ∧ Disjoint T (f i ∪ g j) ∧
      P W T [a,a,a,b] := by
    obtain ⟨R,u,x,r⟩ := remainder (r := 3) rfl fw fs fd i
    obtain ⟨Q,v,y,q⟩ := remainder (r := 1) rfl gw gs gd j
    exact ⟨R ∪ Q,union_subset ((union_subset_union u v).trans sub) (keep i j),
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨x,off.mono u (gs j)⟩,
        disjoint_union_right.mpr ⟨off.symm.mono v (fs i),y⟩⟩,r.join q (off.mono u v)⟩
  obtain ⟨T,tg,ts,w⟩ := rest 0 0
  refine ⟨_,T,tg,ts,w,pair 0 0,noSpread h.toBlocked f g fd gd fg ?_ ?_ ?_ ?_ h.simple 0 0⟩
  · exact fun i => nonempty_iff_ne_empty.mpr fun eq => h.ne a (eq ▸ fw i)
  · exact fun j => nonempty_iff_ne_empty.mpr fun eq => h.ne b (eq ▸ gw j)
  · intro i j
    obtain ⟨R,u,x,r⟩ := rest i j
    exact exhaust h n safe mn u x r
  intro i j k l ik jl win
  exact h.move n (safe.mono_left (union_subset (keep k l) (keep i j)))
    (disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨fd ik.symm,fg k j⟩,
      disjoint_union_right.mpr ⟨(fg i l).symm,gd jl.symm⟩⟩) (pair k l) win

end
end MmsShield


namespace MmsShield
open Finset MmsNext MmsGuard MmsDouble MmsRotate
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {a b c d e t : I} {S T G : Finset α} [Fintype α]

theorem avoidTwo (h : Rigid W C) (n : Roles a b c d e)
    (safe : Disjoint G (C e t)) (mn : Small W e G) (p : P W G [a,a,a,a,b,b])
    (i j : I) : W e (C e t \ (C c i ∪ C c j)) := by
  obtain ⟨S,T,sub,off,r,s,no⟩ := cells h n safe mn p
  obtain ⟨st,ss⟩ := disjoint_union_left.mp (safe.mono_left sub)
  let Z := S ∪ C e t
  have win (k) : W c (C c k ∩ Z) := by
    rcases (h.cut c).2 k Z with w|w
    · exact w
    have d : Disjoint Z (C c k \ Z) := disjoint_sdiff
    obtain ⟨u,v⟩ := disjoint_union_left.mp d
    exact (no (h.move n (disjoint_union_left.mpr ⟨ss,v.symm⟩) u s w)).elim
  rcases (h.cut e).2 t (C c i ∪ C c j) with w|w
  · let L := (univ : Finset I) \ {i,j}
    let X := C e t ∩ (C c i ∪ C c j)
    have size : 3 ≤ L.card := by
      have small : ({i,j} : Finset I).card ≤ 2 := by
        exact (card_insert_le _ _).trans (by simp)
      unfold L
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
    have v : P W (Z \ X) (List.replicate 3 c) := by
      apply reps.mpr
      apply pick (fun k => C c k ∩ Z) size
        (fun _ _ q => Disjoint.mono inter_subset_left inter_subset_left ((h.cut c).1 q))
        (fun k _ => win k)
      intro k hk
      have g := (mem_sdiff.mp hk).2
      simp only [mem_insert,mem_singleton,not_or] at g
      exact subset_sdiff.mpr ⟨inter_subset_right,Disjoint.mono inter_subset_left
        inter_subset_right (disjoint_union_right.mpr ⟨(h.cut c).1 g.1,(h.cut c).1 g.2⟩)⟩
    have q : P W Z [c,c,c,e] := (v.join (one w) sdiff_disjoint).up
      (union_subset sdiff_subset (inter_subset_left.trans subset_union_right))
    exact (h.no3311 n (r.join q (disjoint_union_right.mpr ⟨off,st⟩))).elim
  exact w

theorem closePool (h : Rigid W C) (n : Roles a b c d e)
    (safe : Disjoint G (C e t)) (mn : Small W e G) (p : P W G [a,a,a,a,b,b]) : False := by
  have escape := avoidTwo h n safe mn p
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have perm : ([0,0,0,0,1,1] : List I).Perm [0,0,1,1,0,0] := by decide
  have all : P W G ([a,a,b,b] ++ [a,a]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨S,T,sub,off,x,y⟩ := all.pieces
  have ss := safe.mono_left (subset_union_left.trans sub)
  have no : ¬ P W (univ \ S) (List.replicate 2 c) := by
    intro z
    obtain ⟨f,fw,fs,fd⟩ := reps.mp z
    obtain ⟨i,fi⟩ := h.loc _ _ (fw 0)
    obtain ⟨j,fj⟩ := h.loc _ _ (fw 1)
    have xy : Disjoint S (f 0 ∪ f 1) :=
      disjoint_sdiff.mono_right (union_subset (fs 0) (fs 1))
    have two : P W (f 0 ∪ f 1) [c,c] := (one (fw 0)).join (one (fw 1)) (fd (by decide))
    have dis : Disjoint (S ∪ (f 0 ∪ f 1)) (C e t \ (C c i ∪ C c j)) :=
      disjoint_union_left.mpr ⟨ss.mono_right sdiff_subset,
        disjoint_sdiff.mono_left (union_subset_union fi fj)⟩
    exact h.no a b c e ab ac ae bc be ce
      (((x.join two xy).join (one (escape i j)) dis).up (subset_univ _))
  obtain ⟨L,sz,_,four⟩ := inside (m := 4) h.toBlocked S rfl no
  let H := L.biUnion (C c) ∩ S ∪ T
  have hg : H ⊆ G := (union_subset_union inter_subset_right (Subset.refl _)).trans sub
  have back := mn H hg ⟨c,a,b,d,⟨ac.symm,bc.symm,cd,ce,ab,ad,ae,bd,be,de⟩,
    four.join y (off.mono_left inter_subset_right)⟩
  have keep : S ⊆ L.biUnion (C c) := by
    intro z hz
    exact (mem_inter.mp ((mem_union.mp (back (sub (mem_union_left _ hz)))).resolve_right
      (disjoint_left.mp off hz))).1
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card
    (show L.card < (univ : Finset I).card by rw [sz,card_univ,Fintype.card_fin]; decide)
  have sk : Disjoint S (C c k) := by
    apply Disjoint.mono_left keep
    exact (disjoint_biUnion_left _ _ _).mpr fun i hi => (h.cut c).1 fun eq => hk (eq ▸ hi)
  have u := escape k k
  rw [union_idempotent] at u
  have prot : Disjoint (S ∪ (C e t \ C c k)) (C c k) :=
    disjoint_union_left.mpr ⟨sk,sdiff_disjoint⟩
  exact MmsGuard.impossible h.toBlocked h.cov prot (from221 (a := a) (b := b) (c := e)
    (d := d) h.toBlocked ⟨ab,ae,ad,ac,be,bd,bc,de.symm,ce.symm,cd.symm⟩ prot
    (x.join (one u) (ss.mono_right sdiff_subset)))

theorem Rigid.exclude (h : Rigid W C) (safe : Disjoint S (C e t)) (p : Target W e S) : False := by
  obtain ⟨G,hg,least⟩ := exists_min_image (S.powerset.filter (Target W e)) Finset.card
    ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),p⟩⟩
  obtain ⟨sub,pack⟩ := mem_filter.mp hg
  have gs := mem_powerset.mp sub
  obtain ⟨a,b,c,d,n,w⟩ := pack
  apply closePool h n (safe.mono_left gs) _ w
  intro M u r
  exact (eq_of_subset_of_card_le u (least M (mem_filter.mpr
    ⟨mem_powerset.mpr (u.trans gs),r⟩))).symm.subset

end
end MmsShield

open Finset MmsNext MmsRotate MmsGuard MmsShield

theorem mms_protected_four_two_no_four_four {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (cov : ∀ i x, ∃ j, x ∈ C i j)
    (localWin : ∀ i S, W i S → ∃ j, S ⊆ C i j)
    (simple : ∀ i j X Y, X ⊆ C i j → Y ⊆ C i j → W i X → W i Y → Disjoint X Y → False)
    (no44 : ∀ i j : Fin 5, i ≠ j →
      ¬ mms_pack_slots W ∅ Finset.univ ([i,i,i,i,j,j,j,j].map fun x => (x,false)))
    (a b c d e t : Fin 5) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (p : ∃ l ∈ ([[a,a,a,a,b,b],[a,a,a,b,c]] : List (List (Fin 5))),
      mms_pack_slots W ∅ (Finset.univ \ C e t) (l.map fun x => (x,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)) ∨
    ∃ a b c d : Fin 5, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      mms_pack_slots W ∅ Finset.univ ([a,a,b,b,c,c,d].map fun x => (x,false)) := by
  change P W univ [0,1,2,3,4] ∨
    ∃ i j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ P W univ [i,i,j,j,k,k,l]
  by_contra no
  have h : Rigid W C :=
    ⟨⟨cut,ne,fun w => no (.inl w),fun i j k l ij ik il jk jl kl w =>
      no (.inr ⟨i,j,k,l,ij,ik,il,jk,jl,kl,w⟩)⟩,cov,localWin,simple,no44⟩
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  have safe : Disjoint (univ \ C e t) (C e t) := disjoint_sdiff.symm
  apply h.exclude safe
  obtain ⟨l,hl,w⟩ := p
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl
  · exact ⟨a,b,c,d,n,w⟩
  exact from311 h.toBlocked n safe w
