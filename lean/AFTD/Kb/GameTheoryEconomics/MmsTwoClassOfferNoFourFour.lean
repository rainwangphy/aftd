import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsProtectedFourTwoNoFourFour
import AFTD.Kb.GameTheoryEconomics.MmsTightThreeTwoOneOne
import AFTD.Kb.GameTheoryEconomics.MmsTightFourThreeOneOne
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota
import AFTD.Kb.GameTheoryEconomics.MmsProtectedTwoTwoOne
import AFTD.Kb.GameTheoryEconomics.MmsFourForcesTwoLabels

/-!
# mms_two_class_offer_no_four_four

Topic: fair_division   Node: dafba9fb4097

Provenance: helper lemma. Step toward subadditive_half_mms_five, OP-4106, IN-2979, session 3. Compare arXiv:2612.31277 §4 and arXiv:2502.05141. See state/campaigns/subadditive_half_mms_five/session3.md.

Each of five rows partitions a finite set into five classes. Each row rejects the empty set, each win lies inside one class, wins in a class intersect and at least one side of each cut of a class wins. Assume no two rows can take four disjoint wins each simultaneously. For any two different rows A and E and two different E classes, their union contains an A win, or there are mutually disjoint wins for all five rows or of multiplicities 2,2,2,1 on four distinct rows.
-/

namespace MmsGuardedMix
open Finset MmsNext MmsGuard MmsDouble MmsRotate MmsShield
open scoped Classical
noncomputable section

variable {α : Type} [DecidableEq α] [Fintype α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {a b c d e : I}

theorem blockedSide (h : Rigid W C) (n : Roles a b c d e) {t : I}
    {R T B H : Finset α} (rt : Disjoint R T) (ht : Disjoint H T)
    (into : R ∩ H ⊆ B) (reserve : C e t ⊆ T)
    (p : P W (T \ C e t) [a,a]) (wb : W b B) (wc : W c H)
    (L : Finset I) (big : 3 ≤ L.card) (win : ∀ i ∈ L, W b (C b i ∩ R)) : False := by
  obtain ⟨k,bk⟩ := h.loc b B wb
  have size : 2 ≤ (L.erase k).card :=
    le_trans (by omega : 2 ≤ L.card - 1) pred_card_le_card_erase
  have bp : P W (R \ H) (List.replicate 2 b) := by
    apply reps.mpr
    apply pick (fun i => C b i ∩ R) size
      (fun _ _ z => Disjoint.mono inter_subset_left inter_subset_left ((h.cut b).1 z))
      (fun i hi => win i (mem_erase.mp hi).2)
    intro i hi
    refine subset_sdiff.mpr ⟨inter_subset_right,disjoint_left.mpr ?_⟩
    intro x hx hxH
    obtain ⟨hxC,hxR⟩ := mem_inter.mp hx
    exact disjoint_left.mp ((h.cut b).1 (mem_erase.mp hi).1) hxC
      (bk (into (mem_inter.mpr ⟨hxR,hxH⟩)))
  have sep : Disjoint ((R \ H) ∪ H) T :=
    disjoint_union_left.mpr ⟨rt.mono_left sdiff_subset,ht⟩
  have safe : Disjoint ((T \ C e t) ∪ ((R \ H) ∪ H)) (C e t) :=
    disjoint_union_left.mpr ⟨sdiff_disjoint,sep.mono_right reserve⟩
  have both : P W ((R \ H) ∪ H) [b,b,c] := bp.join (one wc) sdiff_disjoint
  exact MmsGuard.impossible h.toBlocked h.cov safe
    (from221 h.toBlocked n safe (p.join both (sep.symm.mono_left sdiff_subset)))

theorem meet (h : Rigid W C) (n : Roles a b c d e)
    {u v : I} {Y Z X b₁ b₂ c₁ c₂ : Finset α}
    (yz : Disjoint Y Z) (xy : Disjoint X Y) (xz : Disjoint X Z)
    (uy : C e u ⊆ Y) (vz : C e v ⊆ Z)
    (py : P W (Y \ C e u) [a,a]) (pz : P W (Z \ C e v) [a,a])
    (bY : b₁ ⊆ Y) (bZ : b₂ ⊆ Z) (w₁ : W b b₁) (w₂ : W b b₂)
    (s₁ : c₁ ⊆ X ∪ b₁) (s₂ : c₂ ⊆ X ∪ b₂)
    (v₁ : W c c₁) (v₂ : W c c₂) : ¬ Disjoint c₁ c₂ := by
  intro off
  let Q := Y ∪ (c₂ ∩ X)
  have qz : Disjoint Q Z := disjoint_union_left.mpr ⟨yz,xz.mono_left inter_subset_right⟩
  have cz : Disjoint c₁ Z :=
    (disjoint_union_left.mpr ⟨xz,yz.mono_left bY⟩).mono_left s₁
  have cy : Disjoint c₂ Y :=
    (disjoint_union_left.mpr ⟨xy,yz.symm.mono_left bZ⟩).mono_left s₂
  let F := univ.filter fun i => W b (C b i ∩ Q)
  by_cases big : 3 ≤ F.card
  · refine blockedSide h n qz cz ?_ vz pz w₁ v₁ F big (fun _ hi => (mem_filter.mp hi).2)
    intro x hx
    obtain ⟨hq,hc⟩ := mem_inter.mp hx
    have hy := (mem_union.mp hq).resolve_right fun hcx =>
      disjoint_left.mp off hc (mem_inter.mp hcx).1
    exact (mem_union.mp (s₁ hc)).resolve_left (disjoint_left.mp xy.symm hy)
  have size : 3 ≤ (univ \ F).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have qy : Disjoint (univ \ Q) Y := sdiff_disjoint.mono_right subset_union_left
  have win (i) (hi : i ∈ univ \ F) : W b (C b i ∩ (univ \ Q)) := by
    rw [← inter_sdiff_assoc,inter_univ]
    exact ((h.cut b).2 i Q).resolve_left fun w =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,w⟩)
  refine blockedSide h n qy cy ?_ uy py w₂ v₂ _ size win
  intro x hx
  obtain ⟨hq,hc⟩ := mem_inter.mp hx
  exact (mem_union.mp (s₂ hc)).resolve_left fun hxX =>
    (mem_sdiff.mp hq).2 (mem_union_right _ (mem_inter.mpr ⟨hc,hxX⟩))

end
end MmsGuardedMix

namespace MmsGuardedMix
open Finset MmsNext MmsGuard MmsDouble MmsRotate MmsShield
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {a b c d e u v : I} {S T X Y Z B D : Finset α}

structure Board (W : I → Finset α → Prop) (C : I → I → Finset α)
    (a e u v : I) (X Y Z : Finset α) : Prop where
  yz : Disjoint Y Z
  xy : Disjoint X Y
  xz : Disjoint X Z
  uy : C e u ⊆ Y
  vz : C e v ⊆ Z
  py : P W (Y \ C e u) [a,a]
  pz : P W (Z \ C e v) [a,a]
  wx : W a X

theorem Board.flip (s : Board W C a e u v X Y Z) : Board W C a e v u X Z Y :=
  ⟨s.yz.symm,s.xz,s.xy,s.vz,s.uy,s.pz,s.py,s.wx⟩

theorem swapped (n : Roles a b c d e) : Roles a c b d e := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  exact ⟨ac,ab,ad,ae,bc.symm,cd,ce,bd,be,de⟩

variable [Fintype α]

theorem supply (h : Rigid W C) (n : Roles a b c d e) (inc : C e u ⊆ Y)
    (p : P W (Y \ C e u) [a,a]) (k : I) : ∃ B ⊆ Y, W b B ∧ Disjoint B (C b k) := by
  have no : ¬ P W (univ \ Y) (List.replicate 4 b) := by
    intro z
    obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
    have safe : Disjoint ((univ \ Y) ∪ (Y \ C e u)) (C e u) :=
      disjoint_union_left.mpr ⟨sdiff_disjoint.mono_right inc,sdiff_disjoint⟩
    exact h.exclude safe ⟨b,a,c,d,⟨ab.symm,bc,bd,be,ac,ad,ae,cd,ce,de⟩,
      z.join p (sdiff_disjoint.mono_right sdiff_subset)⟩
  obtain ⟨L,sz,w,_⟩ := inside (m := 2) h.toBlocked Y rfl no
  obtain ⟨j,hj,nj⟩ := exists_mem_notMem_of_card_lt_card
    (show ({k} : Finset I).card < L.card by simp [sz])
  exact ⟨_,inter_subset_right,w j hj,Disjoint.mono_left inter_subset_left
    ((h.cut b).1 (fun eq => nj (mem_singleton.mpr eq)))⟩

theorem pull (h : Rigid W C) (bc : b ≠ c) (wb : W b B)
    (all : ∀ j, W c (C c j ∩ (T ∪ B))) (k : I) :
    ∃ R ⊆ T, W b R ∧ Disjoint R (C c k) := by
  have four : P W ((T ∪ B) \ C c k) (List.replicate 4 c) := by
    apply reps.mpr
    apply pick (fun i => C c i ∩ (T ∪ B))
      (show 4 ≤ (univ.erase k).card by simp [I])
      (fun _ _ q => Disjoint.mono inter_subset_left inter_subset_left ((h.cut c).1 q))
      (fun i _ => all i)
    exact fun _ hi => subset_sdiff.mpr ⟨inter_subset_right,
      Disjoint.mono_left inter_subset_left ((h.cut c).1 (mem_erase.mp hi).1)⟩
  obtain ⟨i,j,ij,wi,wj⟩ := mms_four_forces_two_labels h.cut h.ne h.cov h.loc h.simple h.no44
    c b bc.symm _ four
  obtain ⟨l,bl⟩ := h.loc _ _ wb
  obtain ⟨r,rl,wr⟩ : ∃ r, r ≠ l ∧ W b (C b r ∩ ((T ∪ B) \ C c k)) := by
    by_cases eq : i = l
    · exact ⟨j,fun g => ij (eq.trans g.symm),wj⟩
    exact ⟨i,eq,wi⟩
  refine ⟨_,?_,wr,sdiff_disjoint.mono_left inter_subset_right⟩
  intro x hx
  obtain ⟨xx,hx⟩ := mem_inter.mp hx
  exact (mem_union.mp (mem_sdiff.mp hx).1).resolve_right fun g =>
    disjoint_left.mp ((h.cut b).1 rl) xx (bl g)

theorem stock (h : Rigid W C) (n : Roles a b c d e)
    (wx : W a X) (wb : W b B) (xb : Disjoint X B)
    (safe : Disjoint (X ∪ B) (C e v)) (no : ¬ ∃ R ⊆ X ∪ B, W c R) (j : I) :
    W c (C c j ∩ (C e v ∪ X ∪ B)) := by
  rcases (h.cut c).2 j (C e v ∪ X ∪ B) with win|win
  · exact win
  have sep : Disjoint (C e v ∪ X ∪ B) (C c j \ (C e v ∪ X ∪ B)) := disjoint_sdiff
  rw [union_assoc] at sep win
  obtain ⟨u,w⟩ := disjoint_union_left.mp sep
  exact (no (h.move n (disjoint_union_left.mpr ⟨safe,u.symm⟩) w
    ((one wx).join (one wb) xb) win)).elim

theorem alternate (h : Rigid W C) (n : Roles a b c d e) (s : Board W C a e u v X Y Z)
    (bs : B ⊆ Y) (wb : W b B) (no : ¬ ∃ R ⊆ X ∪ B, W c R)
    (ds : D ⊆ Y) (wd : W c D) : ∃ R ⊆ X ∪ D, W b R := by
  by_contra missingB
  have bc : b ≠ c := n.2.2.2.2.1
  have safe : Disjoint (X ∪ Y) (C e v) := (disjoint_union_left.mpr ⟨s.xz,s.yz⟩).mono_right s.vz
  have allC := stock h n s.wx wb (s.xy.mono_right bs)
    (safe.mono_left (union_subset_union (Subset.refl _) bs)) no
  have allB := stock h (swapped n) s.wx wd (s.xy.mono_right ds)
    (safe.mono_left (union_subset_union (Subset.refl _) ds)) missingB
  obtain ⟨R,rs,wr,_⟩ := pull h bc.symm wd allB 0
  obtain ⟨k,rk⟩ := h.loc _ _ wr
  obtain ⟨L,ls,wl,lr⟩ := pull h bc wb allC k
  have q : P W (C e v ∪ X) [b,c] := ((one wl).join (one wr) (lr.mono_right rk)).up
    (union_subset ls rs)
  obtain ⟨f,fw,fs,_⟩ := reps.mp (show P W (Z \ C e v) (List.replicate 2 a) from s.pz)
  have fz : f 0 ⊆ Z := (fs 0).trans sdiff_subset
  have fv : Disjoint (f 0) (C e v) := sdiff_disjoint.mono_left (fs 0)
  have p : P W ((Y \ C e u) ∪ f 0) [a,a,a] := s.py.join (one (fw 0)) (s.yz.mono sdiff_subset fz)
  have sep : Disjoint ((Y \ C e u) ∪ f 0) (C e v ∪ X) :=
    disjoint_union_left.mpr ⟨(disjoint_union_right.mpr
      ⟨s.yz.mono_right s.vz,s.xy.symm⟩).mono_left sdiff_subset,
      disjoint_union_right.mpr ⟨fv,s.xz.symm.mono_left fz⟩⟩
  have prot : Disjoint (((Y \ C e u) ∪ f 0) ∪ (C e v ∪ X)) (C e u) :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨sdiff_disjoint,s.yz.symm.mono fz s.uy⟩,
      disjoint_union_left.mpr ⟨s.yz.symm.mono s.vz s.uy,s.xy.mono_right s.uy⟩⟩
  exact h.exclude prot (from311 h.toBlocked n prot (p.join q sep))

theorem cross (h : Rigid W C) (n : Roles a b c d e)
    (wx : W a X) (wb : W b B) (xb : Disjoint X B)
    (xs : Disjoint X (C e v)) (bs : Disjoint B (C e v))
    (ts : Disjoint T (C e v)) (xt : Disjoint X T) (bt : Disjoint B T)
    (hit : ∃ R ⊆ T, W c R) : ∃ R ⊆ X ∪ B, W c R := by
  obtain ⟨R,r,w⟩ := hit
  exact h.move n (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨xs,bs⟩,ts.mono_left r⟩)
    ((disjoint_union_left.mpr ⟨xt,bt⟩).mono_right r) ((one wx).join (one wb) xb) w

theorem positive (h : Rigid W C) (n : Roles a b c d e) (s : Board W C a e u v X Y Z)
    (bs : B ⊆ Y) (wb : W b B) : ∃ R ⊆ X ∪ B, W c R := by
  by_contra no
  obtain ⟨D,ds,wd,_⟩ := supply h (swapped n) s.uy s.py 0
  obtain ⟨R,r,wr⟩ := alternate h n s bs wb no ds wd
  obtain ⟨i,di⟩ := h.loc _ _ wd
  obtain ⟨D',ds',wd',offD⟩ := supply h (swapped n) s.uy s.py i
  have rd : Disjoint R D' := (disjoint_union_left.mpr
    ⟨s.xy.mono_right ds',offD.symm.mono_left di⟩).mono_left r
  obtain ⟨f,fw,fs,fd⟩ := reps.mp (show P W (Z \ C e v) (List.replicate 2 a) from s.pz)
  have fz (i) : f i ⊆ Z := (fs i).trans sdiff_subset
  have fv (i) : Disjoint (f i) (C e v) := sdiff_disjoint.mono_left (fs i)
  have fx (i) := s.xz.symm.mono_left (fz i)
  have fy (i) := s.yz.symm.mono_left (fz i)
  have yv := s.yz.mono_right s.vz
  have xv := s.xz.mono_right s.vz
  have rv := ((disjoint_union_left.mpr ⟨xv,yv.mono_left ds⟩).mono_left r)
  have fr (i) := (disjoint_union_right.mpr ⟨fx i,(fy i).mono_right ds⟩).mono_right r
  have seed : ∃ Q ⊆ f 1 ∪ R, W c Q := cross h n (fw 1) wr (fr 1) (fv 1) rv
    (yv.mono_left ds') ((fy 1).mono_right ds') rd ⟨_,Subset.refl _,wd'⟩
  obtain ⟨j,bj⟩ := h.loc _ _ wb
  obtain ⟨B',bs',wb',offB⟩ := supply h n s.uy s.py j
  have bb := offB.symm.mono_left bj
  have step {J} (js : J ⊆ Y) (wj : W b J) (jr : Disjoint J R) :
      ∃ Q ⊆ f 0 ∪ J, W c Q :=
    cross h n (fw 0) wj ((fy 0).mono_right js) (fv 0) (yv.mono_left js)
      (disjoint_union_left.mpr ⟨fv 1,rv⟩)
      (disjoint_union_right.mpr ⟨fd (by decide),fr 0⟩)
      (disjoint_union_right.mpr ⟨(fy 1).symm.mono_left js,jr⟩) seed
  apply no
  by_cases br : Disjoint B R
  · have flip : ∃ Q ⊆ f 1 ∪ B', W c Q :=
      cross h n (fw 1) wb' ((fy 1).mono_right bs') (fv 1) (yv.mono_left bs')
        (disjoint_union_left.mpr ⟨fv 0,yv.mono_left bs⟩)
        (disjoint_union_right.mpr ⟨fd (by decide),(fy 1).mono_right bs⟩)
        (disjoint_union_right.mpr ⟨(fy 0).symm.mono_left bs',bb.symm⟩) (step bs wb br)
    exact cross h n s.wx wb (s.xy.mono_right bs) xv (yv.mono_left bs)
      (disjoint_union_left.mpr ⟨fv 1,yv.mono_left bs'⟩)
      (disjoint_union_right.mpr ⟨(fx 1).symm,s.xy.mono_right bs'⟩)
      (disjoint_union_right.mpr ⟨(fy 1).symm.mono_left bs,bb⟩) flip
  obtain ⟨k,rk⟩ := h.loc _ _ wr
  have eq : k = j := by
    by_contra g
    exact br (((h.cut b).1 (Ne.symm g)).mono bj rk)
  subst k
  exact cross h n s.wx wb (s.xy.mono_right bs) xv (yv.mono_left bs)
    (disjoint_union_left.mpr ⟨fv 0,yv.mono_left bs'⟩)
    (disjoint_union_right.mpr ⟨(fx 0).symm,s.xy.mono_right bs'⟩)
    (disjoint_union_right.mpr ⟨(fy 0).symm.mono_left bs,bb⟩)
    (step bs' wb' (offB.mono_right rk))

theorem fixLabel (h : Rigid W C) (n : Roles a b c d e) (s : Board W C a e u v X Y Z) :
    ∃ k, ∀ j, ∃ B ⊆ Y, Disjoint B (C b j) ∧ ∃ R ⊆ X ∪ B, R ⊆ C c k ∧ W c R := by
  obtain ⟨B',bs',wb',_⟩ := supply h n s.vz s.pz 0
  obtain ⟨R',r',wr'⟩ := positive h n s.flip bs' wb'
  obtain ⟨k,rk⟩ := h.loc _ _ wr'
  refine ⟨k,fun j => ?_⟩
  obtain ⟨B,bs,wb,off⟩ := supply h n s.uy s.py j
  obtain ⟨R,r,wr⟩ := positive h n s bs wb
  refine ⟨B,bs,off,R,r,?_,wr⟩
  obtain ⟨l,rl⟩ := h.loc _ _ wr
  have eq : l = k := by
    by_contra g
    exact meet h n s.yz s.xy s.xz s.uy s.vz s.py s.pz bs bs' wb wb' r r' wr wr'
      (((h.cut c).1 g).mono rl rk)
  exact eq ▸ rl

end
end MmsGuardedMix

namespace MmsGuardedMix
open Finset MmsNext MmsGuard MmsDouble MmsRotate MmsShield
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {a b c d e u v : I}

theorem boards (h : Rigid W C) (n : Roles a b c d e) (uv : u ≠ v)
    (f : I → Finset α) (fw : ∀ i, W a (f i))
    (fs : ∀ i, Disjoint (f i) (C e u ∪ C e v))
    (fd : Pairwise fun i j => Disjoint (f i) (f j)) : False := by
  let Y := fun i => C e u ∪ (f i ∪ f 3)
  let Z := fun i => C e v ∪ (f i ∪ f 4)
  have fu (i) := (disjoint_union_right.mp (fs i)).1
  have fv (i) := (disjoint_union_right.mp (fs i)).2
  have board (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (it : i ≠ 3) (il : i ≠ 4) (jt : j ≠ 3) (jl : j ≠ 4) (kt : k ≠ 3) (kl : k ≠ 4) :
      Board W C a e u v (f i) (Y j) (Z k) := by
    constructor
    · simp only [Y,Z,disjoint_union_left,disjoint_union_right]
      exact ⟨⟨(h.cut e).1 uv,fv j,fv 3⟩,
        ⟨(fu k).symm,fd jk,fd kt.symm⟩,(fu 4).symm,fd jl,fd (by decide)⟩
    · exact disjoint_union_right.mpr ⟨fu i,disjoint_union_right.mpr ⟨fd ij,fd it⟩⟩
    · exact disjoint_union_right.mpr ⟨fv i,disjoint_union_right.mpr ⟨fd ik,fd il⟩⟩
    · exact subset_union_left
    · exact subset_union_left
    · exact ((one (fw j)).join (one (fw 3)) (fd jt)).up (subset_sdiff.mpr
        ⟨subset_union_right,disjoint_union_left.mpr ⟨fu j,fu 3⟩⟩)
    · exact ((one (fw k)).join (one (fw 4)) (fd kl)).up (subset_sdiff.mpr
        ⟨subset_union_right,disjoint_union_left.mpr ⟨fv k,fv 4⟩⟩)
    exact fw i
  have first := board 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have second := board 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have third := board 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨kb,pb⟩ := fixLabel h (swapped n) first
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  obtain ⟨kc,pc⟩ := fixLabel (b := d) (c := c) (d := b) h
    ⟨ad,ac,ab,ae,cd.symm,bd.symm,de,bc.symm,ce,be⟩ second
  obtain ⟨kd,pd⟩ := fixLabel (b := b) (c := d) (d := c) h
    ⟨ab,ad,ac,ae,bd,bc,be,cd.symm,de,ce⟩ third
  obtain ⟨K,ks,ko,B,bs,bk,wb⟩ := pb kc
  obtain ⟨L,ls,lo,F,cs,ck,wc⟩ := pc kd
  obtain ⟨M,ms,mo,D,ds,dk,wd⟩ := pd kb
  have bF : Disjoint B F := Disjoint.mono_left bs (disjoint_union_left.mpr
    ⟨Disjoint.mono_right cs (disjoint_union_right.mpr
      ⟨fd (by decide),disjoint_union_right.mpr ⟨fu _,disjoint_union_right.mpr
        ⟨fd (by decide),fd (by decide)⟩⟩ |>.mono_right ls⟩),ko.mono_right ck⟩)
  have cD : Disjoint F D := Disjoint.mono_left cs (disjoint_union_left.mpr
    ⟨Disjoint.mono_right ds (disjoint_union_right.mpr
      ⟨fd (by decide),disjoint_union_right.mpr ⟨fu _,disjoint_union_right.mpr
        ⟨fd (by decide),fd (by decide)⟩⟩ |>.mono_right ms⟩),lo.mono_right dk⟩)
  have dB : Disjoint D B := Disjoint.mono_left ds (disjoint_union_left.mpr
    ⟨Disjoint.mono_right bs (disjoint_union_right.mpr
      ⟨fd (by decide),disjoint_union_right.mpr ⟨fu _,disjoint_union_right.mpr
        ⟨fd (by decide),fd (by decide)⟩⟩ |>.mono_right ks⟩),mo.mono_right bk⟩)
  have sep {i j k : I} {R H : Finset α} (s : Board W C a e u v (f i) (Y j) (Z k))
      (r : R ⊆ f i ∪ H) (l : H ⊆ Y j) : Disjoint R (f 4 ∪ C e v) :=
    Disjoint.mono r (union_subset (subset_union_right.trans subset_union_right) subset_union_left)
      (disjoint_union_left.mpr ⟨s.xz,s.yz.mono_left l⟩)
  have we : W e (C e v) := by
    rcases (h.cut e).2 v ∅ with w|w
    · simp only [inter_empty] at w
      exact (h.ne e w).elim
    simpa using w
  have p : P W (B ∪ F ∪ D) [b,c,d] :=
    ((one wb).join (one wc) bF).join (one wd) (disjoint_union_left.mpr ⟨dB.symm,cD⟩)
  have q : P W (f 4 ∪ C e v) [a,e] := (one (fw 4)).join (one we) (fv 4)
  have all := p.join q (disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨sep first bs ks,sep second cs ls⟩,sep third ds ms⟩)
  exact h.miss ((all.shuffle (pairwiseOrder bc bd ab.symm be cd ac.symm ce ad.symm de ae)).up
    (subset_univ _))

theorem offer (h : Rigid W C) (n : Roles a b c d e) (uv : u ≠ v) :
    ∃ R ⊆ C e u ∪ C e v, W a R := by
  by_contra no
  apply boards h n uv (fun i => C a i \ (C e u ∪ C e v))
  · exact fun i => ((h.cut a).2 i _).resolve_left fun w => no ⟨_,inter_subset_right,w⟩
  · exact fun _ => sdiff_disjoint
  exact fun _ _ hi => Disjoint.mono sdiff_subset sdiff_subset ((h.cut a).1 hi)

end
end MmsGuardedMix

open Finset MmsNext MmsGuard MmsRotate MmsShield MmsGuardedMix

theorem mms_two_class_offer_no_four_four {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (cov : ∀ i x, ∃ j, x ∈ C i j)
    (localWin : ∀ i S, W i S → ∃ j, S ⊆ C i j)
    (simple : ∀ i j X Y, X ⊆ C i j → Y ⊆ C i j → W i X → W i Y → Disjoint X Y → False)
    (no44 : ∀ i j : Fin 5, i ≠ j →
      ¬ mms_pack_slots W ∅ Finset.univ ([i,i,i,i,j,j,j,j].map fun x => (x,false)))
    (a b c d e u v : Fin 5) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (uv : u ≠ v) :
    (∃ R ⊆ C e u ∪ C e v, W a R) ∨
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)) ∨
    ∃ a b c d : Fin 5, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      mms_pack_slots W ∅ Finset.univ ([a,a,b,b,c,c,d].map fun x => (x,false)) := by
  by_contra no
  have h : Rigid W C :=
    ⟨⟨cut,ne,fun w => no (.inr (.inl w)),fun i j k l ij ik il jk jl kl w =>
      no (.inr (.inr ⟨i,j,k,l,ij,ik,il,jk,jl,kl,w⟩))⟩,cov,localWin,simple,no44⟩
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  exact no (.inl (MmsGuardedMix.offer h n uv))
