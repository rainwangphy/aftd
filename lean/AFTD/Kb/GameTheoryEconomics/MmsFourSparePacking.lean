import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsFourMixedCutPacking
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks

/-!
# mms_four_spare_packing

Topic: fair_division   Node: c992298c7695

Provenance: helper lemma. OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/relaxed.md. Experiments 81188, 81190, 81193 and 81194 suggested an unnecessary permutation property. The proof does not use the computation.

Three rows and a fourth each have three internally disjoint classes such that on every cut of each class its row wins one part. The fourth row also has two disjoint winning sets outside all three of its classes. For arbitrary winning predicates on finite subsets this suffices for a disjoint win for every row.
-/

namespace MmsSpare
open Finset MmsReserveFour
open scoped Classical
abbrev I := Fin 3
variable {α : Type} [DecidableEq α]
    {W : I → Finset α → Prop} {R : Finset α → Prop}
    {C : I → I → Finset α} {D : I → Finset α}
    {a b c d e f i j k l : I} {S T U P Q : Finset α}

structure Blocked (W : I → Finset α → Prop) (R : Finset α → Prop)
    (C : I → I → Finset α) (D : I → Finset α) : Prop where
  cut : mms_cut_blocks W C
  dd : Pairwise fun i j => Disjoint (D i) (D j)
  cr : ∀ j S, R (D j ∩ S) ∨ R (D j \ S)
  no : ¬ Good W R

structure Spare (R : Finset α → Prop) (D : I → Finset α) (P Q : Finset α) : Prop where
  p : R P
  q : R Q
  off : Disjoint P Q
  pd : ∀ i, Disjoint P (D i)
  qd : ∀ i, Disjoint Q (D i)

omit [DecidableEq α] in
theorem Spare.swap (s : Spare R D P Q) : Spare R D Q P :=
  ⟨s.q,s.p,s.off.symm,s.qd,s.pd⟩

theorem other (i j : I) : ∃ k : I, k ≠ i ∧ k ≠ j :=
  (show ∀ i j : I, ∃ k : I, k ≠ i ∧ k ≠ j by decide) i j

def Clean (W : I → Finset α → Prop) (C : I → I → Finset α)
    (D : I → Finset α) (a d i : I) :=
  ∃ j k e f, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ d ≠ e ∧ d ≠ f ∧
    W a (C a j ∩ (D e ∪ D f)) ∧ W a (C a k ∩ (D e ∪ D f))

theorem Blocked.clean (h : Blocked W R C D) (a d : I) :
    ∃ i, Clean W C D a d i := by
  obtain ⟨b,ba,_⟩ := other a a
  obtain ⟨c,ca,cb⟩ := other a b
  obtain ⟨e,ed,_⟩ := other d d
  obtain ⟨f,fd,fe⟩ := other d e
  rcases pair ((h.cut a).2 · (D e ∪ D f)) with ⟨j,k,jk,u,v⟩|⟨j,k,jk,u,v⟩
  · obtain ⟨i,ij,ik⟩ := other j k
    exact ⟨i,j,k,e,f,ij,ik,jk,ed.symm,fd.symm,u,v⟩
  exact (h.no (start h.cut (h.cr e) (h.cr f) (h.dd fe.symm) ba.symm ca.symm cb.symm
    u v (Disjoint.mono sdiff_subset sdiff_subset ((h.cut a).1 jk))
    sdiff_disjoint sdiff_disjoint)).elim

theorem Blocked.transfer (h : Blocked W R C D) (ab : a ≠ b) (u : W a S)
    (off : Disjoint S (D d)) :
    ∃ X Y, W b X ∧ W b Y ∧ Disjoint X Y ∧ X ⊆ D d ∪ S ∧ Y ⊆ D d ∪ S := by
  obtain ⟨c,ca,cb⟩ := other a b
  rcases pair ((h.cut b).2 · (D d ∪ S)) with ⟨x,y,xy,v,w⟩|⟨x,y,xy,v,w⟩
  · exact ⟨_,_,v,w,Disjoint.mono inter_subset_left inter_subset_left ((h.cut b).1 xy),
      inter_subset_right,inter_subset_right⟩
  exact (h.no (reserve h.cut (h.cr d) ab.symm cb.symm ca.symm v w u
    (Disjoint.mono sdiff_subset sdiff_subset ((h.cut b).1 xy))
    (sdiff_disjoint.mono_right subset_union_right) (sdiff_disjoint.mono_right subset_union_right)
    (sdiff_disjoint.mono_right subset_union_left) (sdiff_disjoint.mono_right subset_union_left)
    off)).elim


theorem Blocked.trials (h : Blocked W R C D) (s : Spare R D P Q)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (l : I)
    {X Y : Finset α} (u : W a S) (v : W a T) (x : W b X) (y : W b Y)
    (st : Disjoint S T) (sx : Disjoint S X) (sy : Disjoint S Y)
    (tx : Disjoint T X) (ty : Disjoint T Y) (xy : Disjoint X Y)
    (sp : Disjoint S P) (tp : Disjoint T P) (xp : Disjoint X P) (yp : Disjoint Y P)
    (sq : Disjoint S (Q ∩ C c l)) (tq : Disjoint T Q) (xq : Disjoint X Q)
    (yq : Disjoint Y Q) : False := by
  apply h.no
  rcases (h.cut c).2 l (S ∪ X ∪ P) with z|z
  · refine finish ab ac bc v y z s.q ty ?_ ?_ tq yq ?_
    · exact Disjoint.mono_right inter_subset_right (disjoint_union_right.mpr
        ⟨disjoint_union_right.mpr ⟨st.symm,tx⟩,tp⟩)
    · exact Disjoint.mono_right inter_subset_right (disjoint_union_right.mpr
        ⟨disjoint_union_right.mpr ⟨sy.symm,xy.symm⟩,yp⟩)
    refine disjoint_left.mpr fun r hr hq => ?_
    obtain ⟨rc,rz⟩ := mem_inter.mp hr
    rcases mem_union.mp rz with w|w
    · rcases mem_union.mp w with hs|hx
      · exact disjoint_left.mp sq hs (mem_inter.mpr ⟨hq,rc⟩)
      exact disjoint_left.mp xq hx hq
    exact disjoint_left.mp s.off w hq
  exact finish ab ac bc u x z s.p sx
    (disjoint_sdiff.mono_left (subset_union_left.trans subset_union_left))
    (disjoint_sdiff.mono_left (subset_union_right.trans subset_union_left)) sp xp
    (sdiff_disjoint.mono_right subset_union_right)

theorem Blocked.offer (h : Blocked W R C D) (s : Spare R D P Q)
    (ac : a ≠ c) (g : Clean W C D a d i) (l : I) :
    W a (C a i ∩ (D d ∪ P ∪ (Q ∩ C c l))) := by
  obtain ⟨b,ba,bc⟩ := other a c
  obtain ⟨j,k,e,f,ij,ik,jk,de,df,u,v⟩ := g
  have ds : Disjoint (D e ∪ D f) (D d) :=
    disjoint_union_left.mpr ⟨h.dd de.symm,h.dd df.symm⟩
  obtain ⟨X,Y,x,y,xy,hx,hy⟩ := h.transfer ba.symm u (ds.mono_left inter_subset_right)
  rcases (h.cut a).2 i (D d ∪ P ∪ (Q ∩ C c l)) with w|w
  · exact w
  have off : Disjoint (C a i \ (D d ∪ P ∪ (Q ∩ C c l))) (D d ∪ (C a j ∩ (D e ∪ D f))) :=
    disjoint_union_right.mpr ⟨sdiff_disjoint.mono_right (subset_union_left.trans subset_union_left),
      Disjoint.mono sdiff_subset inter_subset_left ((h.cut a).1 ij)⟩
  have kt : Disjoint (C a k ∩ (D e ∪ D f)) (D d ∪ (C a j ∩ (D e ∪ D f))) :=
    disjoint_union_right.mpr ⟨ds.mono_left inter_subset_right,
      Disjoint.mono inter_subset_left inter_subset_left ((h.cut a).1 jk.symm)⟩
  have ps := disjoint_union_left.mpr ⟨(s.pd e).symm,(s.pd f).symm⟩
  have qs := disjoint_union_left.mpr ⟨(s.qd e).symm,(s.qd f).symm⟩
  have pd : Disjoint (D d ∪ (C a j ∩ (D e ∪ D f))) P :=
    disjoint_union_left.mpr ⟨(s.pd d).symm,ps.mono_left inter_subset_right⟩
  have qd : Disjoint (D d ∪ (C a j ∩ (D e ∪ D f))) Q :=
    disjoint_union_left.mpr ⟨(s.qd d).symm,qs.mono_left inter_subset_right⟩
  exact (h.trials s ba.symm ac bc l w v x y
    (Disjoint.mono sdiff_subset inter_subset_left ((h.cut a).1 ik))
    (off.mono_right hx) (off.mono_right hy) (kt.mono_right hx) (kt.mono_right hy) xy
    (sdiff_disjoint.mono_right (subset_union_right.trans subset_union_left))
    (ps.mono_left inter_subset_right) (pd.mono_left hx) (pd.mono_left hy)
    (sdiff_disjoint.mono_right subset_union_right) (qs.mono_left inter_subset_right)
    (qd.mono_left hx) (qd.mono_left hy)).elim


theorem Blocked.lane (h : Blocked W R C D) (s : Spare R D P Q)
    (ac : a ≠ c) (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f)
    (g : Clean W C D c d l) (r : Clean W C D a f k) (j : I) :
    ∃ S, W a S ∧ Disjoint S (C a j) ∧ Disjoint S (D f) ∧ Disjoint S Q ∧
      S ⊆ D e ∪ C c l := by
  obtain ⟨b,ba,bc⟩ := other a c
  obtain ⟨i,ij,ik⟩ := other j k
  obtain ⟨m,mi,mk⟩ := other i k
  obtain ⟨n,nl,_⟩ := other l l
  let X := C c l ∩ (D d ∪ P ∪ (Q ∩ C a m))
  let Z := C a k ∩ (D f ∪ Q ∪ (P ∩ C c n))
  have x : W c X := h.offer s ac.symm g m
  have z : W a Z := h.offer s.swap ac r n
  have x0 : X ⊆ D d ∪ P ∪ (Q ∩ C a m) := inter_subset_right
  have z0 : Z ⊆ D f ∪ Q ∪ (P ∩ C c n) := inter_subset_right
  have xc : X ⊆ C c l := inter_subset_left
  have za : Z ⊆ C a k := inter_subset_left
  have xe : Disjoint X (D e) := Disjoint.mono_left x0 (disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨h.dd de,s.pd e⟩,(s.qd e).mono_left inter_subset_left⟩)
  have ze : Disjoint Z (D e) := Disjoint.mono_left z0 (disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨h.dd ef.symm,s.qd e⟩,(s.pd e).mono_left inter_subset_left⟩)
  have xz : Disjoint X Z := by
    refine disjoint_left.mpr fun t tx tz => ?_
    rcases mem_union.mp (x0 tx) with q|q
    · rcases mem_union.mp (z0 tz) with p|p
      · exact disjoint_left.mp (disjoint_union_left.mpr ⟨disjoint_union_right.mpr
          ⟨h.dd df,(s.qd d).symm⟩,disjoint_union_right.mpr ⟨s.pd f,s.off⟩⟩) q p
      exact disjoint_left.mp ((h.cut c).1 nl) (mem_inter.mp p).2 (xc tx)
    exact disjoint_left.mp ((h.cut a).1 mk) (mem_inter.mp q).2 (za tz)
  rcases (h.cut a).2 i (D e ∪ X) with w|w
  · refine ⟨_,w,((h.cut a).1 ij).mono_left inter_subset_left,?_,?_,
      inter_subset_right.trans (union_subset_union (Subset.refl _) xc)⟩
    · exact (disjoint_union_left.mpr ⟨h.dd ef,Disjoint.mono_left x0
        (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h.dd df,s.pd f⟩,
          (s.qd f).mono_left inter_subset_left⟩)⟩).mono_left inter_subset_right
    refine disjoint_left.mpr fun t ht tq => ?_
    obtain ⟨ta,tu⟩ := mem_inter.mp ht
    rcases mem_union.mp tu with te|tx
    · exact disjoint_left.mp (s.qd e) tq te
    rcases mem_union.mp (x0 tx) with q|q
    · exact disjoint_left.mp (disjoint_union_left.mpr ⟨(s.qd d).symm,s.off⟩) q tq
    exact disjoint_left.mp ((h.cut a).1 mi) (mem_inter.mp q).2 ta
  exact (h.no (reserve h.cut (h.cr e) ac ba.symm bc.symm w z x
    (Disjoint.mono sdiff_subset za ((h.cut a).1 ik))
    (sdiff_disjoint.mono_right subset_union_right) xz.symm
    (sdiff_disjoint.mono_right subset_union_left) ze xe)).elim

theorem Blocked.close (h : Blocked W R C D) (s : Spare R D P Q) : False := by
  choose p hp using h.clean
  obtain ⟨A,u,ua,ud,uq,us⟩ := h.lane s
    (show (0:I) ≠ 2 by decide) (show (0:I) ≠ 1 by decide) (by decide) (by decide)
    (hp 2 0) (hp 0 2) (p 0 1)
  obtain ⟨B,v,vb,vd,vq,vs⟩ := h.lane s
    (show (1:I) ≠ 0 by decide) (show (1:I) ≠ 2 by decide) (by decide) (by decide)
    (hp 0 1) (hp 1 0) (p 1 2)
  obtain ⟨G,w,wc,wd,wq,ws⟩ := h.lane s
    (show (2:I) ≠ 1 by decide) (show (2:I) ≠ 0 by decide) (by decide) (by decide)
    (hp 1 2) (hp 2 1) (p 2 0)
  exact h.no (finish (by decide) (by decide) (by decide) u v w s.q
    ((disjoint_union_right.mpr ⟨ud,ua⟩).mono_right vs)
    ((disjoint_union_right.mpr ⟨wd,wc⟩).mono_right us).symm
    ((disjoint_union_right.mpr ⟨vd,vb⟩).mono_right ws) uq vq wq)

end MmsSpare

open MmsSpare

theorem mms_four_spare_packing {α : Type} [DecidableEq α]
    {W : Fin 3 → Finset α → Prop} {R : Finset α → Prop}
    {C : Fin 3 → Fin 3 → Finset α} {D : Fin 3 → Finset α}
    (cut : mms_cut_blocks W C) (dd : Pairwise fun i j => Disjoint (D i) (D j))
    (cr : ∀ j S, R (D j ∩ S) ∨ R (D j \ S))
    {P Q : Finset α} (p : R P) (q : R Q) (pq : Disjoint P Q)
    (pd : ∀ i, Disjoint P (D i)) (qd : ∀ i, Disjoint Q (D i)) :
    ∃ (X : Fin 3 → Finset α) (Y : Finset α), (∀ i, W i (X i)) ∧ R Y ∧
      Pairwise (fun i j => Disjoint (X i) (X j)) ∧ ∀ i, Disjoint (X i) Y := by
  by_contra bad
  have h : Blocked W R C D := ⟨cut,dd,cr,bad⟩
  exact h.close (P := P) (Q := Q) ⟨p,q,pq,pd,qd⟩
