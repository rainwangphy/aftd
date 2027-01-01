import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxThreeHalfFloorReduction
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_twin_three_reserves

Topic: fair_division   Node: 3ac8fb0bac11

Provenance: helper lemma. OP-7, IN-3872. First duplication at k=4 in arXiv:2410.13580, Conjecture 1. Adapt arXiv:2612.45371, Proposition 6 and Appendices C.1, D.1–D.2 to three free bundles with the twins as cutters. The earlier two-helper division is in efx_three_agents_additive_exists.

Suppose three helper rows and two copies of a common row on at least three goods have positive additive values. Assume distinct subset sums for the common row. If there is no complete EFX allocation, the following hold. In a partition into five slots, three are free if two distinct helpers can receive the other two and pass every one-good deletion test. There exist free A,B,T such that their minimum common value K is positive and maximized among all free triples. T has value K. A and B each exceed K and every one-good deletion brings their common value down to at most K. At this T minimize, over all such choices of A,B, the sum over helpers and over D in A,B of the maximum of that helper’s value of T and all her deletion values of D. For the chosen triple, in every seating of two helpers, the missing helper strictly prefers some deletion of an occupied slot to each of A,B,T. Moreover any prescribed pair of helpers can be seated, with each strictly preferring her own slot to each of A,B,T. The seating may depend on the pair.
-/

set_option maxHeartbeats 900000
namespace EfxThreeFree
open Finset EfxTwin
variable {m : ℕ}
abbrev I := Fin 3
abbrev Row (m : ℕ) := Fin m → ℝ
abbrev Rows (m : ℕ) := I → Row m
variable {f h w : Row m} {u : Rows m} {P Q A B T C L U J S : Bag m} {a b c : I}
def Pos (f : Row m) := ∀ x, 0 < f x
def Apart (a b c : I) := a ≠ b ∧ a ≠ c ∧ b ≠ c
def Pack (P Q A B T : Bag m) :=
  Disjoint P Q ∧ Disjoint P A ∧ Disjoint P B ∧ Disjoint P T ∧
  Disjoint Q A ∧ Disjoint Q B ∧ Disjoint Q T ∧ Disjoint A B ∧
  Disjoint A T ∧ Disjoint B T ∧ P ∪ Q ∪ A ∪ B ∪ T = univ
def OK (f : Row m) (P Q A B T : Bag m) :=
  Pass f P Q ∧ Pass f P A ∧ Pass f P B ∧ Pass f P T
def Two (u : Rows m) (a b : I) (P Q A B T : Bag m) :=
  a ≠ b ∧ Pack P Q A B T ∧ OK (u a) P Q A B T ∧ OK (u b) Q P A B T
def Free (u : Rows m) (A B T : Bag m) := ∃ a b P Q, Two u a b P Q A B T
def Cap (u : Rows m) (w : Row m) (r : ℝ) :=
  ∀ A B T, Free u A B T → r < EfxTwin.V w A → r < EfxTwin.V w B → r < EfxTwin.V w T → False
def Solved (u : Rows m) (w : Row m) :=
  ∃ (a b c : I) (P Q A B T : Bag m), Apart a b c ∧ Two u a b P Q A B T ∧
    OK (u c) A B T P Q ∧ OK w B A T P Q ∧ OK w T A B P Q

lemma packSwap (e : Pack P Q A B T) : Pack P Q B A T := by
  simp only [Pack,disjoint_left,Finset.ext_iff,mem_union,mem_univ] at e ⊢
  grind
lemma packRot (e : Pack P Q A B T) : Pack P Q B T A := by
  simp only [Pack,disjoint_left,Finset.ext_iff,mem_union,mem_univ] at e ⊢
  grind
lemma packRev (e : Pack P Q A B T) : Pack Q P A B T := by
  simp only [Pack,disjoint_left,Finset.ext_iff,mem_union,mem_univ] at e ⊢
  grind
lemma recut (e : Pack P Q A B T) (s : Split (P ∪ Q) J L) : Pack J L A B T := by
  simp only [Pack,Split,disjoint_left,Finset.ext_iff,mem_union,mem_univ] at e s ⊢
  grind
lemma Two.rev (d : Two u a b P Q A B T) : Two u b a Q P A B T :=
  ⟨d.1.symm,packRev d.2.1,d.2.2.2,d.2.2.1⟩
lemma Two.sw (d : Two u a b P Q A B T) : Two u a b P Q B A T := by
  obtain ⟨h,e,⟨x,y,z,t⟩,l,r,s,v⟩ := d
  exact ⟨h,packSwap e,⟨x,z,y,t⟩,l,s,r,v⟩
lemma Two.rot (d : Two u a b P Q A B T) : Two u a b P Q B T A := by
  obtain ⟨h,e,⟨x,y,z,t⟩,l,r,s,v⟩ := d
  exact ⟨h,packRot e,⟨x,z,t,y⟩,l,s,v,r⟩

lemma floorcut {r s : ℝ} (pf : Pos f) (ph : Pos h) (d : Split S P Q)
    (fp : r ≤ EfxTwin.V f P) (fq : r ≤ EfxTwin.V f Q) (hh : 2 * s ≤ EfxTwin.V h S) :
    ∃ X Y, Split S X Y ∧ r ≤ EfxTwin.V f X ∧ s ≤ EfxTwin.V h Y ∧ Pass f X Y ∧ Pass h Y X := by
  classical
  let F := univ.filter fun z : Bag m × Bag m => Split S z.1 z.2
  obtain ⟨⟨X,Y⟩,e,k⟩ := F.exists_max_image (fun z => min (EfxTwin.V f z.1) (EfxTwin.V f z.2))
    ⟨(P,Q),mem_filter.mpr ⟨mem_univ _,d⟩⟩
  have dd : Split S X Y := (mem_filter.mp e).2
  have top (J L : Bag m) (t : Split S J L) : min (EfxTwin.V f J) (EfxTwin.V f L) ≤ min (EfxTwin.V f X) (EfxTwin.V f Y) :=
    k (J,L) (mem_filter.mpr ⟨mem_univ _,t⟩)
  have cut {U W : Bag m} (t : Split S U W) (l : min (EfxTwin.V f X) (EfxTwin.V f Y) ≤ EfxTwin.V f U) :
      Pass f U W := by
    intro x hx
    by_contra! he
    have g : EfxTwin.V f U < EfxTwin.V f (insert x U) := sm pf (ssubset_insert (disjoint_left.mp t.1.symm hx))
    exact (lt_min g he).not_ge ((top _ _ (t.move hx)).trans l)
  have lo := le_min_iff.mp ((le_min fp fq).trans (top P Q d))
  have v := dd.sum h
  rcases le_total (EfxTwin.V h X) (EfxTwin.V h Y) with g|g
  · exact ⟨X,Y,dd,lo.1,by linarith,cut dd (min_le_left _ _),pass_le ph g⟩
  exact ⟨Y,X,dd.rev,lo.2,by linarith,cut dd.rev (min_le_right _ _),pass_le ph g⟩

lemma absorb (pf : Pos f) (ph : Pos h) (d : Disjoint P Q)
    (e : Disjoint (P ∪ Q) U) (x : Pass f P Q) (y : Pass h Q P) :
    ∃ X Y, Split (P ∪ Q ∪ U) X Y ∧ EfxTwin.V f P ≤ EfxTwin.V f X ∧ EfxTwin.V h Q ≤ EfxTwin.V h Y ∧
      Pass f X Y ∧ Pass h Y X := by
  have s : Split (P ∪ Q ∪ U) P (Q ∪ U) := by
    simp only [Split,disjoint_left,Finset.ext_iff,mem_union] at d e ⊢
    grind
  have t : Split (P ∪ Q ∪ U) Q (P ∪ U) := by
    simp only [Split,disjoint_left,Finset.ext_iff,mem_union] at d e ⊢
    grind
  by_cases a : EfxTwin.V f (Q ∪ U) ≤ EfxTwin.V f P
  · exact ⟨_,_,s,le_rfl,(sm ph).monotone subset_union_left,pass_le pf a,
      pass_shrink ph y subset_union_left Subset.rfl⟩
  by_cases b : EfxTwin.V h (P ∪ U) ≤ EfxTwin.V h Q
  · exact ⟨_,_,t.rev,(sm pf).monotone subset_union_left,le_rfl,
      pass_shrink pf x subset_union_left Subset.rfl,pass_le ph b⟩
  exact floorcut pf ph s le_rfl (le_of_not_ge a) (by linarith [t.sum h])

lemma shrink (hu : ∀ i, Pos (u i)) (d : Two u a b P Q A B T) (sub : J ⊆ A) :
    ∃ X Y, Two u a b X Y J B T ∧ EfxTwin.V (u a) P ≤ EfxTwin.V (u a) X ∧ EfxTwin.V (u b) Q ≤ EfxTwin.V (u b) Y := by
  obtain ⟨ne,e,⟨x,xa,xb,xt⟩,y,ya,yb,yt⟩ := d
  have dj : Disjoint (P ∪ Q) (A \ J) := (disjoint_union_left.mpr
    ⟨e.2.1,e.2.2.2.2.1⟩).mono_right sdiff_subset
  obtain ⟨X,Y,s,hX,hY,l,r⟩ := absorb (hu a) (hu b) e.1 dj x y
  have pack : Pack X Y J B T := by
    have j : ∀ z ∈ J, z ∈ A := fun _ hz => sub hz
    simp only [Pack,Split,disjoint_left,Finset.ext_iff,mem_union,mem_sdiff,mem_univ] at e s ⊢
    grind
  refine ⟨X,Y,⟨ne,pack,⟨l,?_,fun z hz => (xb z hz).trans hX,fun z hz => (xt z hz).trans hX⟩,
    r,?_,fun z hz => (yb z hz).trans hY,fun z hz => (yt z hz).trans hY⟩,hX,hY⟩
  · exact fun z hz => (pass_shrink (hu a) xa Subset.rfl sub z hz).trans hX
  · exact fun z hz => (pass_shrink (hu b) ya Subset.rfl sub z hz).trans hY
end EfxThreeFree

namespace EfxThreeFree
open Finset EfxTwin
variable {m : ℕ} {w f : Row m} {u : Rows m} {P Q A B T C L U J S : Bag m} {a b c : I} {r : ℝ}

def One (u : Rows m) (w : Row m) (r : ℝ) (P : Bag m) :=
  ∃ (c : I) (Q A B T : Bag m), Pack P Q A B T ∧ OK (u c) P Q A B T ∧
    r < EfxTwin.V w Q ∧ r < EfxTwin.V w A ∧ r < EfxTwin.V w B ∧ r < EfxTwin.V w T

lemma fourCut (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w r)
    (e : Pack P Q A B T) (ok : OK (u c) P Q A B T)
    (q : r < EfxTwin.V w Q) (x : r < EfxTwin.V w A) (y : r < EfxTwin.V w B) (z : r < EfxTwin.V w T)
    (low : ∀ D, One u w r D → P.card ≤ D.card) (ac : a ≠ c) :
    ∃ X Y, Split (P ∪ Q) X Y ∧
      (∀ Z ∈ ({A,B,T} : Finset (Bag m)), Pass (u a) X Z ∧ Pass (u a) Y Z) := by
  have pf := hu a
  have miss : ∀ D ∈ ({Q,A,B,T} : Finset (Bag m)), ¬ Pass (u a) D P := by
    intro D hd pd
    obtain ⟨M,hm,top⟩ := ({Q,A,B,T} : Finset (Bag m)).exists_max_image (EfxTwin.V (u a)) ⟨D,hd⟩
    have hd' : Pass (u a) M P := fun g hg => (pd g hg).trans (top D hd)
    have lq := pass_le pf (top Q (by simp))
    have lx := pass_le pf (top A (by simp))
    have ly := pass_le pf (top B (by simp))
    have lz := pass_le pf (top T (by simp))
    obtain ⟨oq,ox,oy,oz⟩ := ok
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with hm|hm|hm|hm <;> subst M
    · exact cap A B T ⟨c,a,P,_,ac.symm,e,⟨oq,ox,oy,oz⟩,hd',lx,ly,lz⟩ x y z
    · have e' : Pack P A Q B T := by
        simp only [Pack,disjoint_left,Finset.ext_iff,mem_union,mem_univ] at e ⊢
        grind
      exact cap Q B T ⟨c,a,P,A,ac.symm,e',⟨ox,oq,oy,oz⟩,hd',lq,ly,lz⟩ q y z
    · have e' : Pack P B Q A T := by
        simp only [Pack,disjoint_left,Finset.ext_iff,mem_union,mem_univ] at e ⊢
        grind
      exact cap Q A T ⟨c,a,P,B,ac.symm,e',⟨oy,oq,ox,oz⟩,hd',lq,lx,lz⟩ q x z
    · have e' : Pack P T Q A B := by
        simp only [Pack,disjoint_left,Finset.ext_iff,mem_union,mem_univ] at e ⊢
        grind
      exact cap Q A B ⟨c,a,P,T,ac.symm,e',⟨oz,oq,ox,oy⟩,hd',lq,lx,ly⟩ q x y
  have mp := miss Q (by simp)
  unfold Pass at mp
  push Not at mp
  obtain ⟨t,ht,_⟩ := mp
  obtain ⟨g,hg,best⟩ := P.exists_max_image (fun i => EfxTwin.V (u a) (P.erase i)) ⟨t,ht⟩
  have all (D) (hd : D ∈ ({A,B,T} : Finset (Bag m))) :
      EfxTwin.V (u a) D ≤ EfxTwin.V (u a) (P.erase g) := by
    by_contra! lt
    exact miss D (mem_insert_of_mem hd) (fun i hi => (best i hi).trans lt.le)
  have inc : EfxTwin.V (u a) (P.erase g) ≤ EfxTwin.V (u a) (insert g Q) := by
    by_contra! lt
    have e' : Pack (P.erase g) (insert g Q) A B T := by
      simp only [Pack,disjoint_left,Finset.ext_iff,mem_union,mem_univ,mem_insert,mem_erase] at e ⊢
      grind
    exact (card_erase_lt_of_mem hg).not_ge (low _ ⟨a,_,_,_,_,e',
      ⟨pass_le pf lt.le,pass_le pf (all A (by simp)),pass_le pf (all B (by simp)),pass_le pf (all T (by simp))⟩,
      q.trans_le ((sm hw).monotone (subset_insert _ _)),x,y,z⟩)
  have d : Split (P ∪ Q) (P.erase g) (insert g Q) := by
    simpa [union_comm Q P] using (Split.move (S:=Q ∪ P) ⟨e.1.symm,rfl⟩ hg).rev
  exact ⟨_,_,d,fun D hd => ⟨pass_le pf (all D hd),pass_le pf ((all D hd).trans inc)⟩⟩

lemma noFour (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w r) (start : One u w r S) :
    False := by
  classical
  let F := univ.filter (One u w r)
  obtain ⟨P,hp,low⟩ := F.exists_min_image card ⟨S,mem_filter.mpr ⟨mem_univ _,start⟩⟩
  obtain ⟨c,Q,A,B,T,e,ok,q,x,y,z⟩ := (mem_filter.mp hp).2
  obtain ⟨a,b,ac,bc,ab⟩ := (by decide : ∀ c : I, ∃ a b, a ≠ c ∧ b ≠ c ∧ a ≠ b) c
  have cut {i : I} (hi : i ≠ c) := fourCut hu hw cap e ok q x y z (fun D h => low D (mem_filter.mpr ⟨mem_univ _,h⟩)) hi
  obtain ⟨X,Y,d,xy⟩ := cut ac
  obtain ⟨R,W,s,rw⟩ := cut bc
  have get (i : I) (D L : Bag m)
      (p : ∀ Z ∈ ({A,B,T} : Finset (Bag m)), Pass (u i) D Z ∧ Pass (u i) L Z)
      (N : Bag m) (ge : min (EfxTwin.V (u i) D) (EfxTwin.V (u i) L) ≤ EfxTwin.V (u i) N) :
      Pass (u i) N A ∧ Pass (u i) N B ∧ Pass (u i) N T := by
    have test (Z) (hz : Z ∈ ({A,B,T} : Finset (Bag m))) : Pass (u i) N Z :=
      fun g hg => (le_min ((p Z hz).1 g hg) ((p Z hz).2 g hg)).trans ge
    exact ⟨test _ (by simp),test _ (by simp),test _ (by simp)⟩
  obtain ⟨J,L,t,fa,fb,sa,sb⟩ := floorcut (hu a) (hu b) d
    (min_le_left (EfxTwin.V (u a) X) (EfxTwin.V (u a) Y)) (min_le_right _ _)
    (s:=min (EfxTwin.V (u b) R) (EfxTwin.V (u b) W)) (by
      linarith [s.sum (u b),min_le_left (EfxTwin.V (u b) R) (EfxTwin.V (u b) W),min_le_right (EfxTwin.V (u b) R) (EfxTwin.V (u b) W)])
  exact cap A B T ⟨a,b,J,L,ab,recut e t,⟨sa,get a X Y xy _ fa⟩,sb,get b R W rw _ fb⟩ x y z
end EfxThreeFree

namespace EfxThreeFree
open Finset EfxTwin
variable {m : ℕ} {w f : Row m} {u : Rows m} {P Q A B T C L U J S : Bag m} {a b c : I} {r : ℝ}
lemma packA (e : Pack P Q A B T) : Pack A Q P B T := by
  simp only [Pack,disjoint_left,Finset.ext_iff,mem_union,mem_univ] at e ⊢
  grind

lemma noFive (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w r)
    (e : Pack P Q A B T)
    (p : r < EfxTwin.V w P) (q : r < EfxTwin.V w Q) (x : r < EfxTwin.V w A) (y : r < EfxTwin.V w B) (z : r < EfxTwin.V w T) :
    False := by
  obtain ⟨M,hm,top⟩ := ({P,Q,A,B,T} : Finset (Bag m)).exists_max_image (EfxTwin.V (u 0)) ⟨P,by simp⟩
  have lp := pass_le (hu 0) (top P (by simp))
  have lq := pass_le (hu 0) (top Q (by simp))
  have lx := pass_le (hu 0) (top A (by simp))
  have ly := pass_le (hu 0) (top B (by simp))
  have lz := pass_le (hu 0) (top T (by simp))
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with hm|hm|hm|hm|hm <;> subst M
  · exact noFour hu hw cap (S:=P) ⟨0,Q,A,B,T,e,⟨lq,lx,ly,lz⟩,q,x,y,z⟩
  · exact noFour hu hw cap (S:=Q) ⟨0,P,A,B,T,packRev e,⟨lp,lx,ly,lz⟩,p,x,y,z⟩
  · exact noFour hu hw cap (S:=A) ⟨0,Q,P,B,T,packA e,⟨lq,lp,ly,lz⟩,q,p,y,z⟩
  · exact noFour hu hw cap (S:=B) ⟨0,Q,P,A,T,packA (packSwap e),⟨lq,lp,lx,lz⟩,q,p,x,z⟩
  · exact noFour hu hw cap (S:=T) ⟨0,Q,P,A,B,packA (packRot (packRot e)),⟨lq,lp,lx,ly⟩,q,p,x,y⟩

lemma cleanL (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (e : Pack L T A B J) (x : EfxTwin.V w T < EfxTwin.V w A) (y : EfxTwin.V w T < EfxTwin.V w B) (z : EfxTwin.V w T < EfxTwin.V w J) :
    Pass w T L := by
  intro g hg
  by_contra! bad
  have d : Split (L ∪ T) (L.erase g) (insert g T) := by
    simpa [union_comm T L] using (Split.move (S:=T ∪ L) ⟨e.1.symm,rfl⟩ hg).rev
  exact noFive hu hw cap (recut e d) bad (sm hw (ssubset_insert (disjoint_left.mp e.1 hg))) x y z

def Covers (f : Row m) (P A B J : Bag m) := Pass f P A ∧ Pass f P B ∧ Pass f P J

lemma improve (pf : Pos f) (d : Pack L T A B J)
    (high : ∀ g ∈ L, Covers f (L.erase g) A B J → ¬Pass f (L.erase g) (insert g T))
    (g) (hg : g ∈ L) (dg : Covers f (L.erase g) A B J) :
    ∃ X Y, Split (L ∪ T) X Y ∧ Covers f X A B J ∧ Covers f Y A B J := by
  have lt : EfxTwin.V f (L.erase g) < EfxTwin.V f (insert g T) :=
    lt_of_not_ge (fun h => high g hg dg (pass_le pf h))
  have s : Split (L ∪ T) (L.erase g) (insert g T) := by
    simpa [union_comm T L] using (Split.move (S:=T ∪ L) ⟨d.1.symm,rfl⟩ hg).rev
  exact ⟨_,_,s,dg,fun i hi => (dg.1 i hi).trans lt.le,
    fun i hi => (dg.2.1 i hi).trans lt.le,fun i hi => (dg.2.2 i hi).trans lt.le⟩

lemma exclusive (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (e : Pack L T A B J) (x : EfxTwin.V w T < EfxTwin.V w A) (y : EfxTwin.V w T < EfxTwin.V w B) (z : EfxTwin.V w T < EfxTwin.V w J)
    (bSeat : OK (u b) L T A B J) (ne : a ≠ b)
    (bc : ∃ X Y, Split (L ∪ T) X Y ∧ Covers (u b) X A B J ∧ Covers (u b) Y A B J) :
    ¬ Covers (u a) T A B J ∧ ∀ g ∈ L, ¬ Covers (u a) (L.erase g) A B J := by
  have lo (g) (hg : g ∈ L) (dl : Covers (u a) (L.erase g) A B J) :
      ¬Pass (u a) (L.erase g) (insert g T) := by
    intro yes
    have s : Split (L ∪ T) (L.erase g) (insert g T) := by
      simpa [union_comm T L] using (Split.move (S:=T ∪ L) ⟨e.1.symm,rfl⟩ hg).rev
    exact noFour hu hw cap (S:=L.erase g) ⟨a,_,_,_,_,recut e s,⟨yes,dl⟩,
      sm hw (ssubset_insert (disjoint_left.mp e.1 hg)),x,y,z⟩
  have notL (g) (hg : g ∈ L) (dl : Covers (u a) (L.erase g) A B J) : False := by
    obtain ⟨X,Y,s,hx,hy⟩ := improve (hu a) e lo g hg dl
    obtain ⟨R,W,t,hr,hw'⟩ := bc
    obtain ⟨P,Q,d,pa,pb,pq,qp⟩ := floorcut (hu a) (hu b) s
      (min_le_left (EfxTwin.V (u a) X) (EfxTwin.V (u a) Y)) (min_le_right _ _)
      (s:=min (EfxTwin.V (u b) R) (EfxTwin.V (u b) W)) (by
        linarith [t.sum (u b),min_le_left (EfxTwin.V (u b) R) (EfxTwin.V (u b) W),min_le_right (EfxTwin.V (u b) R) (EfxTwin.V (u b) W)])
    have combine (f : Row m) (D E F : Bag m) (p : Covers f D A B J) (q : Covers f E A B J)
        (ge : min (EfxTwin.V f D) (EfxTwin.V f E) ≤ EfxTwin.V f F) : Covers f F A B J :=
      ⟨fun i hi => (le_min (p.1 i hi) (q.1 i hi)).trans ge,
       fun i hi => (le_min (p.2.1 i hi) (q.2.1 i hi)).trans ge,
       fun i hi => (le_min (p.2.2 i hi) (q.2.2 i hi)).trans ge⟩
    exact cap A B J ⟨a,b,P,Q,ne,recut e d,⟨pq,combine _ X Y _ hx hy pa⟩,qp,combine _ R W _ hr hw' pb⟩ x y z
  refine ⟨fun ok => ?_,notL⟩
  have tl : Pass (u a) T L := by
    intro g hg
    by_contra! lt
    exact notL g hg ⟨fun i hi => (ok.1 i hi).trans lt.le,
      fun i hi => (ok.2.1 i hi).trans lt.le,fun i hi => (ok.2.2 i hi).trans lt.le⟩
  exact cap A B J ⟨b,a,L,T,ne.symm,e,bSeat,tl,ok⟩ x y z
end EfxThreeFree

namespace EfxThreeFree
open Finset EfxTwin
variable {m : ℕ} {w f : Row m} {u : Rows m} {P Q A B T C L U J S : Bag m} {a b c : I} {r : ℝ}
noncomputable def price (f : Row m) (T A : Bag m) :=
  (insert (EfxTwin.V f T) (A.image (fun g => EfxTwin.V f (A.erase g)))).max' (insert_nonempty _ _)
noncomputable def Phi (u : Rows m) (T A : Bag m) := ∑ i, price (u i) T A

lemma priceLe {d : ℝ} (h : EfxTwin.V f T ≤ d) (k : ∀ g ∈ A, EfxTwin.V f (A.erase g) ≤ d) :
    price f T A ≤ d := by
  unfold price
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with eq|hh
  · exact eq ▸ h
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hh
  exact k _ hg
lemma lePrice : EfxTwin.V f T ≤ price f T A := le_max' _ _ (mem_insert_self _ _)
lemma erasePrice {g} (hg : g ∈ A) : EfxTwin.V f (A.erase g) ≤ price f T A :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (fun g => EfxTwin.V f (A.erase g)) hg))

lemma adv (_pf : Pos f)
    (t : ¬ Covers f T A B J) (l : ∀ g ∈ L, ¬ Covers f (L.erase g) A B J)
    (D : Bag m) (hd : Covers f D A B J) :
    EfxTwin.V f T < EfxTwin.V f D ∧ Pass f D L := by
  have bad {Z} (e : ¬ Covers f Z A B J) : EfxTwin.V f Z < EfxTwin.V f D := by
    by_contra! k
    exact e ⟨fun i hi => (hd.1 i hi).trans k,
      fun i hi => (hd.2.1 i hi).trans k,fun i hi => (hd.2.2 i hi).trans k⟩
  exact ⟨bad t,fun g hg => (bad (l g hg)).le⟩

lemma dropPrice (pf : Pos f) (t : ¬ Covers f T A B J) (l : ∀ g ∈ L, ¬ Covers f (L.erase g) A B J)
    (noB : ¬ OK f B A J T L) (noJ : ¬ OK f J A B T L) :
    price f T J < price f T A ∧ OK f A B J T L := by
  have hi (X) (xx : Covers f X A B J) (eq : X = B ∨ X = J) : False := by
    obtain ⟨g,r⟩ := adv pf t l X xx
    rcases eq with rfl|rfl
    · exact noB ⟨xx.1,xx.2.2,pass_le pf g.le,r⟩
    exact noJ ⟨xx.1,xx.2.1,pass_le pf g.le,r⟩
  have cover (X) (d : max (EfxTwin.V f B) (EfxTwin.V f J) ≤ EfxTwin.V f X) (p : Pass f X A) : Covers f X A B J :=
    ⟨p,pass_le pf ((max_le_iff.mp d).1),pass_le pf ((max_le_iff.mp d).2)⟩
  have h : ∃ g ∈ A, max (EfxTwin.V f B) (EfxTwin.V f J) < EfxTwin.V f (A.erase g) := by
    by_contra! low
    rcases le_total (EfxTwin.V f B) (EfxTwin.V f J) with cmp|cmp
    · have le := (max_eq_right cmp).le
      exact hi J (cover J le (fun g hg => (low g hg).trans le)) (.inr rfl)
    have le := (max_eq_left cmp).le
    exact hi B (cover B le (fun g hg => (low g hg).trans le)) (.inl rfl)
  obtain ⟨g,hg,gt⟩ := h
  have p : max (EfxTwin.V f B) (EfxTwin.V f J) < EfxTwin.V f A := gt.trans_le ((sm pf).monotone (erase_subset _ _))
  have ok := cover A p.le (pass_le pf le_rfl)
  obtain ⟨z,hl⟩ := adv pf t l A ok
  have pt : EfxTwin.V f T < price f T A := by
    by_contra! bad
    exact t (cover T (gt.le.trans ((erasePrice hg).trans bad)) (fun i hi => (erasePrice hi).trans bad))
  exact ⟨lt_of_le_of_lt (priceLe (le_max_left (EfxTwin.V f T) (EfxTwin.V f J)) (fun j _ =>
    ((sm pf).monotone (erase_subset j J)).trans (le_max_right _ _)))
    (max_lt pt (((le_max_right _ _).trans_lt gt).trans_le (erasePrice hg))),
    ok.2.1,ok.2.2,pass_le pf z.le,hl⟩
end EfxThreeFree

namespace EfxThreeFree
open Finset EfxTwin
variable {m : ℕ} {w f : Row m} {u : Rows m} {P Q A B T C L U J S : Bag m} {a b c : I} {r : ℝ}
def Clean (w : Row m) (T A : Bag m) := EfxTwin.V w T < EfxTwin.V w A ∧ Pass w T A

lemma pay (hw : Pos w) (d : Clean w T B) (e : OK w T A B P Q) : OK w B A T P Q :=
  ⟨fun x hx => (e.1 x hx).trans d.1.le,pass_le hw d.1.le,
    fun x hx => (e.2.2.1 x hx).trans d.1.le,fun x hx => (e.2.2.2 x hx).trans d.1.le⟩

lemma finish (hw : Pos w) (abc : Apart a b c) (e : Pack L T A B J)
    (dA : Clean w T A) (dB : Clean w T B) (dJ : Clean w T J)
    (hl : Pass w T L) (hb : OK (u b) L T A B J)
    (ha : OK (u a) A B J T L) (hc : OK (u c) B A J T L) :
    Solved u w := by
  have e' : Pack A L B J T := by
    simp only [Pack,disjoint_left,Finset.ext_iff,mem_union,mem_univ] at e ⊢
    grind
  have own : OK w T B J A L := ⟨dB.2,dJ.2,dA.2,hl⟩
  exact ⟨a,b,c,A,L,B,J,T,abc,⟨abc.1,e',⟨ha.2.2.2,ha.1,ha.2.1,ha.2.2.1⟩,
    hb.2.1,hb.2.2.1,hb.2.2.2,hb.1⟩,⟨hc.2.1,hc.2.2.1,hc.1,hc.2.2.2⟩,pay hw dJ own,own⟩

lemma drop (hw : Pos w) (hu : ∀ i, Pos (u i)) (cap : Cap u w (EfxTwin.V w T)) (no : ¬Solved u w)
    (abc : Apart a b c) (e : Pack L T A B J)
    (dA : Clean w T A) (dB : Clean w T B) (dJ : Clean w T J)
    (hb : OK (u b) L T A B J)
    (bc : ∃ X Y, Split (L ∪ T) X Y ∧ Covers (u b) X A B J ∧ Covers (u b) Y A B J)
    (hc : OK (u c) A B J T L) :
    price (u a) T J < price (u a) T A ∧ OK (u a) A B J T L := by
  have hl := cleanL hu hw cap e dA.1 dB.1 dJ.1
  have other : Apart c b a := ⟨abc.2.2.symm,abc.2.1.symm,abc.1.symm⟩
  obtain ⟨t,l⟩ := exclusive hu hw cap e dA.1 dB.1 dJ.1 hb abc.1 bc
  apply dropPrice (hu a) t l
  · exact fun ha => no (finish hw other e dA dB dJ hl hb hc ha)
  intro ha
  exact no (finish hw other (packSwap (packRot (packRot e))) dA dJ dB hl
    ⟨hb.1,hb.2.1,hb.2.2.2,hb.2.2.1⟩ ⟨hc.2.1,hc.1,hc.2.2⟩ ha)

lemma descent (hw : Pos w) (hu : ∀ i, Pos (u i)) (cap : Cap u w (EfxTwin.V w T)) (no : ¬Solved u w)
    (abc : Apart a b c) (two : Two u a b P Q A B T)
    (dA : Clean w T A) (dB : Clean w T B) (dJ : Clean w T J) (sub : J ⊂ P)
    (hc : OK (u c) A B T P Q) :
    Phi u T J < Phi u T A := by
  let W := P \ J
  let L := Q ∪ W
  have ss : ∀ z ∈ J, z ∈ P := fun _ hz => sub.1 hz
  obtain ⟨_,e,_,ob⟩ := two
  have newPack : Pack L T A B J := by
    unfold L W
    simp only [Pack,disjoint_left,Finset.ext_iff,mem_union,mem_sdiff,mem_univ] at e ⊢
    grind
  have old : Pack Q (T ∪ W) A B J := by
    unfold W
    simp only [Pack,disjoint_left,Finset.ext_iff,mem_union,mem_sdiff,mem_univ] at e ⊢
    grind
  have cov : Covers (u b) Q A B J :=
    ⟨ob.2.1,ob.2.2.1,pass_shrink (hu b) ob.1 Subset.rfl sub.1⟩
  have inc : EfxTwin.V w T < EfxTwin.V w (T ∪ W) := by
    obtain ⟨i,hi,hj⟩ := exists_of_ssubset sub
    apply sm hw
    refine ⟨subset_union_left,fun he => ?_⟩
    exact disjoint_left.mp e.2.2.2.1 hi (he (mem_union_right T (mem_sdiff.mpr ⟨hi,hj⟩)))
  have high : EfxTwin.V (u b) Q < EfxTwin.V (u b) (T ∪ W) := by
    by_contra! le
    exact noFour hu hw cap (S:=Q) ⟨b,_,_,_,_,old,⟨pass_le (hu b) le,cov⟩,
      inc,dA.1,dB.1,dJ.1⟩
  have pb : price (u b) T J ≤ price (u b) T A := by
    apply priceLe lePrice
    intro g hg
    have dg := ob.1 g (sub.1 hg)
    have sp : Split P J W := ⟨disjoint_sdiff_self_right,union_sdiff_of_subset sub.1⟩
    have st : Split (T ∪ W) T W := ⟨newPack.1.symm.mono_right subset_union_right,rfl⟩
    unfold EfxTwin.V at dg high ⊢
    rw [additive_valuation_erase_of_mem _ _ _ hg]
    rw [additive_valuation_erase_of_mem _ _ _ (sub.1 hg)] at dg
    apply le_trans _ (lePrice (f:=u b) (T:=T) (A:=A))
    linarith [sp.sum (u b),st.sum (u b)]
  have ql : Q ⊆ L := subset_union_left
  have hl : OK (u b) L T A B J :=
    ⟨pass_shrink (hu b) ob.2.2.2 ql Subset.rfl,pass_shrink (hu b) cov.1 ql Subset.rfl,
     pass_shrink (hu b) cov.2.1 ql Subset.rfl,pass_shrink (hu b) cov.2.2 ql Subset.rfl⟩
  have s : Split (L ∪ T) Q (T ∪ W) := by
    refine ⟨old.1,?_⟩
    ext
    simp only [L,mem_union]
    tauto
  have bc : ∃ X Y, Split (L ∪ T) X Y ∧ Covers (u b) X A B J ∧ Covers (u b) Y A B J :=
    ⟨_,_,s,cov,fun g hg => (cov.1 g hg).trans high.le,
      fun g hg => (cov.2.1 g hg).trans high.le,fun g hg => (cov.2.2 g hg).trans high.le⟩
  obtain ⟨ct,cl⟩ := exclusive hu hw cap newPack dA.1 dB.1 dJ.1 hl abc.2.2.symm bc
  have cj := pass_shrink (hu c) hc.2.2.1 Subset.rfl sub.1
  have cal := (adv (hu c) ct cl A ⟨pass_le (hu c) le_rfl,hc.1,cj⟩).2
  obtain ⟨pa,ha⟩ := drop hw hu cap no abc newPack dA dB dJ hl bc ⟨hc.1,cj,hc.2.1,cal⟩
  have pc := (drop hw hu cap no ⟨abc.2.2.symm,abc.2.1.symm,abc.1.symm⟩
    newPack dA dB dJ hl bc ha).1
  refine sum_lt_sum ?_ ⟨a,mem_univ _,pa⟩
  intro i _
  rcases EfxThird.all3 abc.1 abc.2.1 abc.2.2 i with rfl|rfl|rfl
  · exact pa.le
  · exact pb
  · exact pc.le
end EfxThreeFree

namespace EfxThreeFree
open Finset EfxTwin
variable {m : ℕ} {w f : Row m} {u : Rows m} {P Q A B T C L U J S : Bag m} {a b c : I}
def Minimum (u : Rows m) (w : Row m) (T A B : Bag m) :=
  Free u A B T ∧ Clean w T A ∧ Clean w T B ∧
    ∀ J L, Free u J L T → Clean w T J → Clean w T L →
      Phi u T A + Phi u T B ≤ Phi u T J + Phi u T L
lemma Minimum.sw (d : Minimum u w T A B) : Minimum u w T B A := by
  obtain ⟨⟨a,b,P,Q,h⟩,p,q,r⟩ := d
  exact ⟨⟨_,_,_,_,h.sw⟩,q,p,fun J L f g i => by rw [add_comm];exact r J L f g i⟩
lemma selectClean (gt : EfxTwin.V w T < EfxTwin.V w P) : ∃ J ⊆ P, Clean w T J := by
  classical
  let F := P.powerset.filter (fun X => EfxTwin.V w T < EfxTwin.V w X)
  obtain ⟨J,hJ,lo⟩ := F.exists_min_image card
    ⟨P,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,gt⟩⟩
  obtain ⟨s,h⟩ := mem_filter.mp hJ
  have sub := mem_powerset.mp s
  refine ⟨J,sub,h,fun g hg => ?_⟩
  by_contra! bad
  exact (card_erase_lt_of_mem hg).not_ge (lo _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),bad⟩))

lemma swapHolder (abc : Apart a b c) (two : Two u a b P Q A B T)
    (hc : OK (u c) A B T P Q) : Two u c b A Q P B T :=
  ⟨abc.2.2.symm,packA two.2.1,⟨hc.2.2.2,hc.2.2.1,hc.1,hc.2.1⟩,
    two.2.2.2.2.1,two.2.2.2.1,two.2.2.2.2.2⟩

lemma lowP (hw : Pos w) (hu : ∀ i, Pos (u i)) (cap : Cap u w (EfxTwin.V w T)) (no : ¬Solved u w)
    (mn : Minimum u w T A B) (abc : Apart a b c) (two : Two u a b P Q A B T)
    (hc : OK (u c) A B T P Q) : Pass w T P := by
  intro g hg
  by_contra! bad
  obtain ⟨J,s,cl⟩ := selectClean bad
  have sub : J ⊂ P := s.trans_ssubset (erase_ssubset hg)
  obtain ⟨X,Y,t,_⟩ := shrink hu (swapHolder abc two hc) sub.1
  have lt := descent hw hu cap no abc two mn.2.1 mn.2.2.1 cl sub hc
  exact (add_lt_add_left lt (Phi u T B)).not_ge (mn.2.2.2 J B ⟨_,_,_,_,t⟩ cl mn.2.2.1)

lemma noA (hw : Pos w) (hu : ∀ i, Pos (u i)) (cap : Cap u w (EfxTwin.V w T)) (no : ¬Solved u w)
    (mn : Minimum u w T A B) (abc : Apart a b c) (two : Two u a b P Q A B T)
    (hc : OK (u c) A B T P Q) : False := by
  have p := lowP hw hu cap no mn abc two hc
  have q := lowP hw hu cap no mn ⟨abc.1.symm,abc.2.2,abc.2.1⟩ two.rev
    ⟨hc.1,hc.2.1,hc.2.2.2,hc.2.2.1⟩
  have t : OK w T A B P Q := ⟨mn.2.1.2,mn.2.2.1.2,p,q⟩
  exact no ⟨a,b,c,P,Q,A,B,T,abc,two,hc,pay hw mn.2.2.1 t,t⟩

lemma noT (hw : Pos w) (cap : Cap u w (EfxTwin.V w T)) (no : ¬Solved u w)
    (mn : Minimum u w T A B) (abc : Apart a b c) (two : Two u a b P Q A B T)
    (hc : OK (u c) T A B P Q) : False := by
  have sa := mn.2.1
  have sb := mn.2.2.1
  have p : EfxTwin.V w P ≤ EfxTwin.V w T := by
    by_contra! bad
    exact cap P A B ⟨_,_,_,_,swapHolder abc two.rot.rot hc⟩ bad sa.1 sb.1
  have q : EfxTwin.V w Q ≤ EfxTwin.V w T := by
    by_contra! bad
    exact cap Q A B ⟨_,_,_,_,swapHolder ⟨abc.1.symm,abc.2.2,abc.2.1⟩ two.rev.rot.rot
      ⟨hc.1,hc.2.1,hc.2.2.2,hc.2.2.1⟩⟩ bad sa.1 sb.1
  have t : OK w T A B P Q := ⟨sa.2,sb.2,pass_le hw p,pass_le hw q⟩
  have va := pay hw sa (show OK w T B A P Q from ⟨t.2.1,t.1,t.2.2⟩)
  have vb := pay hw sb t
  exact no ⟨a,b,c,P,Q,T,A,B,abc,two.rot.rot,hc,⟨va.2.1,va.1,va.2.2⟩,⟨vb.2.1,vb.1,vb.2.2⟩⟩

def Block (u : Rows m) (A B T : Bag m) :=
  ∀ a b c P Q, Apart a b c → Two u a b P Q A B T →
    ∃ D ∈ ({P,Q} : Finset (Bag m)), ∃ g ∈ D,
      max (EfxTwin.V (u c) A) (max (EfxTwin.V (u c) B) (EfxTwin.V (u c) T)) < EfxTwin.V (u c) (D.erase g)

lemma blocked (hw : Pos w) (hu : ∀ i, Pos (u i)) (cap : Cap u w (EfxTwin.V w T)) (no : ¬Solved u w)
    (mn : Minimum u w T A B) : Block u A B T := by
  intro a b c P Q abc two
  by_contra! h
  let t := EfxTwin.V (u c) T
  let x := EfxTwin.V (u c) A
  let y := EfxTwin.V (u c) B
  have fit (D : Bag m) (d : max x (max y t) ≤ EfxTwin.V (u c) D) : Seat (u c) D P Q :=
    ⟨fun g hg => (h P (by simp) g hg).trans d,fun g hg => (h Q (by simp) g hg).trans d⟩
  rcases le_total (max y t) x with lo|hi
  · exact noA hw hu cap no mn abc two
      ⟨pass_le (hu c) ((le_max_left _ _).trans lo),pass_le (hu c) ((le_max_right _ _).trans lo),
        fit A (max_eq_left lo).le⟩
  rcases le_total t y with cmp|cmp
  · rw [max_eq_left cmp] at hi
    exact noA hw hu cap no mn.sw abc two.sw ⟨pass_le (hu c) hi,pass_le (hu c) cmp,
      fit B (max_le hi (max_eq_left cmp).le)⟩
  rw [max_eq_right cmp] at hi
  exact noT hw cap no mn abc two ⟨pass_le (hu c) hi,pass_le (hu c) cmp,
    fit T (max_le hi (max_eq_right cmp).le)⟩
end EfxThreeFree

namespace EfxThreeFree
open Finset EfxTwin
variable {m : ℕ} {w f : Row m} {u : Rows m} {P Q A B T C L U J S : Bag m} {a b c : I}
lemma seed (hm : 3 ≤ m) (hu : ∀ i, Pos (u i)) (hw : Pos w) :
    ∃ A B T, Free u A B T ∧ 0 < EfxTwin.V w A ∧ 0 < EfxTwin.V w B ∧ 0 < EfxTwin.V w T := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  let k : Fin m := ⟨2,by omega⟩
  have ne : i ≠ j := by simp [i,j]
  have nk : i ≠ k := by simp [i,k]
  have jk : j ≠ k := by simp [j,k]
  let R := univ \ ({i,j,k} : Bag m)
  obtain ⟨X,Y,d,_,_,xy,yx⟩ := absorb (P:=∅) (Q:=∅) (U:=R)
    (hu 0) (hu 1) (by simp) (by simp) (by simp [Pass]) (by simp [Pass])
  have e : Pack X Y {i} {j} {k} := by
    simp only [Pack,Split,R,disjoint_left,Finset.ext_iff,mem_union,notMem_empty,mem_sdiff,mem_insert,
      mem_singleton,mem_univ] at d ⊢
    grind
  have singleton (a : I) (Z : Bag m) (g : Fin m) : Pass (u a) Z {g} := by
    intro x hx
    obtain rfl := mem_singleton.mp hx
    rw [erase_singleton]
    exact (sm (hu a)).monotone (empty_subset _)
  have pos (g : Fin m) : 0 < EfxTwin.V w {g} := by simpa [EfxTwin.V,additive_valuation] using hw g
  exact ⟨_,_,_,⟨0,1,X,Y,by decide,e,⟨xy,singleton _ _ _,singleton _ _ _,singleton _ _ _⟩,
    yx,singleton _ _ _,singleton _ _ _,singleton _ _ _⟩,pos i,pos j,pos k⟩

lemma start (hm : 3 ≤ m) (hu : ∀ i, Pos (u i)) (hw : Pos w) (inj : Function.Injective (EfxTwin.V w)) :
    ∃ T A B, 0 < EfxTwin.V w T ∧ Cap u w (EfxTwin.V w T) ∧ Minimum u w T A B := by
  classical
  obtain ⟨A₀,B₀,T₀,seed₀,x₀,y₀,z₀⟩ := seed hm hu hw
  let F := univ.filter fun p : Bag m × Bag m × Bag m => Free u p.1 p.2.1 p.2.2
  let v := fun p : Bag m × Bag m × Bag m => min (min (EfxTwin.V w p.1) (EfxTwin.V w p.2.1)) (EfxTwin.V w p.2.2)
  obtain ⟨⟨X,Y,Z⟩,hd,top⟩ := F.exists_max_image v
    ⟨(A₀,B₀,T₀),mem_filter.mpr ⟨mem_univ _,seed₀⟩⟩
  let K := v (X,Y,Z)
  have pos : 0 < K := (lt_min (lt_min x₀ y₀) z₀).trans_le
    (top (A₀,B₀,T₀) (mem_filter.mpr ⟨mem_univ _,seed₀⟩))
  have cap : Cap u w K := fun A B T h p q r =>
    (lt_min (lt_min p q) r).not_ge (top (A,B,T) (mem_filter.mpr ⟨mem_univ _,h⟩))
  have t : Free u X Y Z := (mem_filter.mp hd).2
  obtain ⟨a,b,P,Q,two⟩ := t
  have le : K ≤ EfxTwin.V w X ∧ K ≤ EfxTwin.V w Y ∧ K ≤ EfxTwin.V w Z :=
    ⟨(min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),min_le_right _ _⟩
  have dist {A B : Bag m} (d : Disjoint A B) (p : K ≤ EfxTwin.V w A) (h : EfxTwin.V w A = K) (q : K ≤ EfxTwin.V w B) :
      K < EfxTwin.V w B := by
    by_contra! k
    have eq := inj (h.trans (le_antisymm k q).symm)
    subst B
    rw [disjoint_self.mp d] at p
    exact pos.not_ge (by simpa [EfxTwin.V,additive_valuation] using p)
  have d := two.2.1.2.2.2.2.2.2.2
  have first : ∃ A B T, Two u a b P Q A B T ∧ EfxTwin.V w T = K ∧ K < EfxTwin.V w A ∧ K < EfxTwin.V w B := by
    have alt : EfxTwin.V w X = K ∨ EfxTwin.V w Y = K ∨ EfxTwin.V w Z = K := by
      dsimp [K,v]; grind
    rcases alt with h|h|h
    · exact ⟨_,_,_,two.rot,h,dist d.1 le.1 h le.2.1,dist d.2.1 le.1 h le.2.2⟩
    · exact ⟨_,_,_,two.rot.rot,h,dist d.2.2.1 le.2.1 h le.2.2,dist d.1.symm le.2.1 h le.1⟩
    exact ⟨_,_,_,two,h,dist d.2.1.symm le.2.2 h le.1,dist d.2.2.1.symm le.2.2 h le.2.1⟩
  obtain ⟨A,B,T,ht,hk,x,y⟩ := first
  rw [← hk] at pos cap x y
  obtain ⟨J,sj,cj⟩ := selectClean x
  obtain ⟨L,sl,cl⟩ := selectClean y
  obtain ⟨D,E,hde,_⟩ := shrink hu ht sj
  obtain ⟨G,H,hgh,_⟩ := shrink hu hde.sw sl
  let M := univ.filter fun p : Bag m × Bag m =>
    Free u p.1 p.2 T ∧ Clean w T p.1 ∧ Clean w T p.2
  obtain ⟨⟨R,W⟩,mem,lo⟩ := M.exists_min_image (fun p => Phi u T p.1 + Phi u T p.2)
    ⟨(L,J),mem_filter.mpr ⟨mem_univ _,⟨a,b,G,H,hgh⟩,cl,cj⟩⟩
  obtain ⟨hf,hr,hz⟩ := (mem_filter.mp mem).2
  exact ⟨T,R,W,pos,cap,hf,hr,hz,fun I J h j k => lo (I,J) (mem_filter.mpr ⟨mem_univ _,h,j,k⟩)⟩
end EfxThreeFree

namespace EfxThreeFree
open Finset EfxTwin
variable {m : ℕ} {w f : Row m} {u : Rows m} {P Q A B T C L U J S : Bag m} {a b c : I}
noncomputable def bar (f : Row m) (A B T : Bag m) := max (EfxTwin.V f A) (max (EfxTwin.V f B) (EfxTwin.V f T))
def Strong (u : Rows m) (a b : I) (A B T : Bag m) :=
  ∃ P Q, Two u a b P Q A B T ∧ bar (u a) A B T < EfxTwin.V (u a) P ∧ bar (u b) A B T < EfxTwin.V (u b) Q
lemma barOK (pf : Pos f) (x : bar f A B T ≤ EfxTwin.V f P) (y : Pass f P Q) : OK f P Q A B T :=
  ⟨y,pass_le pf (le_max_left _ _ |>.trans x),
    pass_le pf ((le_max_left _ _).trans ((le_max_right _ _).trans x)),
    pass_le pf ((le_max_right _ _).trans ((le_max_right _ _).trans x))⟩
lemma Strong.rev (s : Strong u a b A B T) : Strong u b a A B T := by
  obtain ⟨_,_,e,l,r⟩ := s
  exact ⟨_,_,e.rev,r,l⟩
lemma need (hu : ∀ i, Pos (u i)) (h : Block u A B T) (abc : Apart a b c)
    (d : Two u a b P Q A B T) (miss : ¬(bar (u c) A B T < EfxTwin.V (u c) Q ∧ Pass (u c) Q P)) :
    ∃ g ∈ P, max (bar (u c) A B T) (EfxTwin.V (u c) Q) < EfxTwin.V (u c) (P.erase g) := by
  obtain ⟨D,hd,x,hx,lt⟩ := h _ _ _ _ _ abc d
  by_cases y : bar (u c) A B T < EfxTwin.V (u c) Q
  · have fail : ¬ Pass (u c) Q P := fun o => miss ⟨y,o⟩
    unfold Pass at fail
    push Not at fail
    obtain ⟨g,hg,k⟩ := fail
    exact ⟨g,hg,max_lt (y.trans k) k⟩
  rcases mem_insert.mp hd with rfl|s
  · exact ⟨x,hx,max_lt lt ((le_of_not_gt y).trans_lt lt)⟩
  rw [mem_singleton.mp s] at lt
  exact (y (lt.trans_le ((sm (hu c)).monotone (erase_subset _ _)))).elim

lemma wanted (pf : Pos f) (e : Pack P Q A B T)
    (d : ∃ g ∈ P, max (bar f A B T) (EfxTwin.V f Q) < EfxTwin.V f (P.erase g))
    (no : ∀ g ∈ P, bar f A B T < EfxTwin.V f (P.erase g) → ¬ Pass f (P.erase g) (insert g Q)) :
    ∃ X Y, Split (P ∪ Q) X Y ∧ bar f A B T < EfxTwin.V f X ∧ bar f A B T < EfxTwin.V f Y := by
  obtain ⟨g,hg,lt⟩ := d
  have h := (max_lt_iff.mp lt).1
  have s : Split (P ∪ Q) (P.erase g) (insert g Q) := by
    simpa [union_comm Q P] using (Split.move (S:=Q ∪ P) ⟨e.1.symm,rfl⟩ hg).rev
  exact ⟨_,_,s,h,h.trans (lt_of_not_ge (fun ge => no g hg h (pass_le pf ge)))⟩

lemma switch (hu : ∀ i, Pos (u i)) (h : Block u A B T)
    (abc : Apart a b c) (d : Two u a b P Q A B T) (pa : bar (u a) A B T < EfxTwin.V (u a) P) :
    Strong u a c A B T := by
  classical
  let R := fun D => ∃ i j L, ((i = a ∧ j = c) ∨ (i = c ∧ j = a)) ∧
    Apart i b j ∧ Two u i b D L A B T ∧ bar (u i) A B T < EfxTwin.V (u i) D
  obtain ⟨D,mem,lo⟩ := (univ.filter R).exists_min_image card
    ⟨P,mem_filter.mpr ⟨mem_univ _,a,c,Q,.inl ⟨rfl,rfl⟩,abc,d,pa⟩⟩
  obtain ⟨i,j,L,ij,dist,dl,left⟩ := (mem_filter.mp mem).2
  suffices Strong u i j A B T by
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact this
    · exact this.rev
  have other : Apart j b i := ⟨dist.2.2.symm,dist.2.1.symm,dist.1.symm⟩
  by_cases jl : bar (u j) A B T < EfxTwin.V (u j) L ∧ Pass (u j) L D
  · exact ⟨D,L,⟨dist.2.1,dl.2.1,dl.2.2.1,barOK (hu j) jl.1.le jl.2⟩,left,jl.1⟩
  have dj := need hu h dist dl jl
  obtain ⟨g,hg,gt⟩ := dj
  have strong := gt.trans_le ((sm (hu j)).monotone (erase_subset _ _))
  have vj := (max_lt_iff.mp strong).1
  have e : Two u j b D L A B T := ⟨other.1,dl.2.1,
    barOK (hu j) vj.le (pass_le (hu j) (max_lt_iff.mp strong).2.le),dl.2.2.2⟩
  by_cases il : bar (u i) A B T < EfxTwin.V (u i) L ∧ Pass (u i) L D
  · exact Strong.rev ⟨D,L,⟨other.2.1,dl.2.1,e.2.2.1,barOK (hu i) il.1.le il.2⟩,vj,il.1⟩
  have di := need hu h other e il
  have stop (k) (hk : k = i ∨ k = j) (z) (hz : z ∈ D)
      (up : bar (u k) A B T < EfxTwin.V (u k) (D.erase z)) (p : Pass (u k) (D.erase z) (insert z L)) :
      False := by
    have dd : Split (D ∪ L) (D.erase z) (insert z L) := by
      simpa [union_comm L D] using (Split.move (S:=L ∪ D) ⟨dl.2.1.1.symm,rfl⟩ hz).rev
    obtain ⟨bp,ba,bb,bt⟩ := dl.2.2.2
    have bok : OK (u b) (insert z L) (D.erase z) A B T :=
      ⟨pass_shrink (hu b) bp (subset_insert _ _) (erase_subset _ _),
        pass_shrink (hu b) ba (subset_insert _ _) Subset.rfl,
        pass_shrink (hu b) bb (subset_insert _ _) Subset.rfl,
        pass_shrink (hu b) bt (subset_insert _ _) Subset.rfl⟩
    have kn : k ≠ b := hk.elim (fun eq => eq.symm ▸ dist.1) (fun eq => eq.symm ▸ other.1)
    have t : Two u k b (D.erase z) (insert z L) A B T :=
      ⟨kn,recut dl.2.1 dd,barOK (hu k) up.le p,bok⟩
    apply (card_erase_lt_of_mem hz).not_ge
    apply lo
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases hk with rfl|rfl
    · exact ⟨_,_,_,ij,dist,t,up⟩
    · exact ⟨_,_,_,by tauto,other,t,up⟩
  obtain ⟨X,Y,s,x,y⟩ := wanted (hu i) dl.2.1 di (stop i (.inl rfl))
  obtain ⟨U,W,t,l,r⟩ := wanted (hu j) dl.2.1 ⟨g,hg,gt⟩ (stop j (.inr rfl))
  obtain ⟨M,N,v,p,q,mp,nq⟩ := floorcut (hu i) (hu j) s
    (min_le_left (EfxTwin.V (u i) X) (EfxTwin.V (u i) Y)) (min_le_right _ _)
    (s:=min (EfxTwin.V (u j) U) (EfxTwin.V (u j) W)) (by
      linarith [t.sum (u j),min_le_left (EfxTwin.V (u j) U) (EfxTwin.V (u j) W),min_le_right (EfxTwin.V (u j) U) (EfxTwin.V (u j) W)])
  have pm := (lt_min x y).trans_le p
  have qn := (lt_min l r).trans_le q
  exact ⟨M,N,⟨dist.2.1,recut dl.2.1 v,barOK (hu i) pm.le mp,barOK (hu j) qn.le nq⟩,pm,qn⟩
end EfxThreeFree

namespace EfxThreeFree
open Finset EfxTwin
variable {m : ℕ} {w f : Row m} {u : Rows m} {P Q A B T C L U J S : Bag m} {a b c : I}
lemma pair (hu : ∀ i, Pos (u i)) (h : Block u A B T) (free : Free u A B T) :
    ∃ i j, Strong u i j A B T := by
  obtain ⟨a,b,P,Q,two⟩ := free
  obtain ⟨c,ac,bc⟩ := EfxThird.three a b two.1
  obtain ⟨D,hd,x,hx,lt⟩ := h a b c P Q ⟨two.1,ac,bc⟩ two
  have get (i j : I) (ij : i ≠ j) (ic : i ≠ c) (jc : j ≠ c)
      (X Y : Bag m) (d : Two u i j X Y A B T) (big : bar (u c) A B T < EfxTwin.V (u c) X)
      (best : EfxTwin.V (u c) Y ≤ EfxTwin.V (u c) X) : Strong u c i A B T :=
    switch hu h ⟨jc.symm,ic.symm,ij.symm⟩
      (show Two u c j X Y A B T from ⟨jc.symm,d.2.1,barOK (hu c) big.le
        (pass_le (hu c) best),d.2.2.2⟩) big
  have le : bar (u c) A B T < max (EfxTwin.V (u c) P) (EfxTwin.V (u c) Q) := by
    have high := lt.trans_le ((sm (hu c)).monotone (erase_subset _ _))
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact high.trans_le (le_max_left _ _)
    · exact high.trans_le (le_max_right _ _)
  rcases le_total (EfxTwin.V (u c) Q) (EfxTwin.V (u c) P) with g|g
  · rw [max_eq_left g] at le
    exact ⟨c,a,get a b two.1 ac bc P Q two le g⟩
  rw [max_eq_right g] at le
  exact ⟨c,b,get b a two.1.symm bc ac Q P two.rev le g⟩

lemma prescribe (hu : ∀ i, Pos (u i)) (h : Block u A B T) (free : Free u A B T) :
    ∀ i j, i ≠ j → Strong u i j A B T := by
  obtain ⟨a,b,s⟩ := pair hu h free
  obtain ⟨P,Q,d,left,right⟩ := s
  obtain ⟨c,ac,bc⟩ := EfxThird.three a b d.1
  have sa : Strong u a b A B T := ⟨P,Q,d,left,right⟩
  have sb := switch hu h ⟨d.1,ac,bc⟩ d left
  have sc := switch hu h ⟨d.1.symm,bc,ac⟩ d.rev right
  intro i j ne
  have all := EfxThird.all3 d.1 ac bc
  rcases all i with hi|hi|hi <;> rcases all j with hj|hj|hj <;>
    rw [hi,hj] at ne ⊢ <;>
    first | exact (ne rfl).elim | exact sa | exact sa.rev | exact sb | exact sb.rev | exact sc | exact sc.rev
end EfxThreeFree

set_option maxHeartbeats 1500000
namespace EfxThreeFree
open Finset EfxTwin
variable {m : ℕ} {w f : Row m} {u : Rows m} {P Q A B T C L U J S : Bag m} {a b c : I}

abbrev profile (u : Rows m) (w : Row m) : Fin 5 → Row m := ![u 0,u 1,u 2,w,w]

lemma give (v : Fin 5 → Fin m → ℝ) (X : Fin 5 → Bag m)
    (par : is_partial_allocation X) (cov : ∀ g, ∃ i, g ∈ X i)
    (label : Fin 5 → Fin 5) (inj : Function.Injective label)
    (ok : ∀ i j, i ≠ j → Pass (v (label i)) (X i) (X j)) :
    ∃ σ, is_efx_goods v σ := by
  choose s hs using cov
  let σ := fun g => label (s g)
  have eq (i) : bundle_of σ (label i) = X i := by
    ext g
    constructor
    · intro hg
      have h := inj (show label (s g) = label i from (mem_filter.mp hg).2)
      exact h ▸ hs g
    intro hg
    refine mem_filter.mpr ⟨mem_univ _,congrArg label ?_⟩
    by_contra h
    exact disjoint_left.mp (par _ _ h) (hs g) hg
  refine ⟨σ,?_⟩
  intro i j ne
  obtain ⟨k,rfl⟩ := (Finite.injective_iff_surjective.mp inj) i
  obtain ⟨l,rfl⟩ := (Finite.injective_iff_surjective.mp inj) j
  rw [eq,eq]
  exact ok k l (fun h => ne (congrArg label h))

abbrev idx (i : I) : Fin 5 := i.castSucc.castSucc
lemma row (u : Rows m) (w : Row m) (i : I) : profile u w (idx i) = u i := by fin_cases i <;> rfl

lemma row3 (u : Rows m) (w : Row m) : profile u w 3 = w := rfl
lemma row4 (u : Rows m) (w : Row m) : profile u w 4 = w := rfl
lemma real (s : Solved u w) : ∃ σ, is_efx_goods (profile u w) σ := by
  obtain ⟨a,b,c,P,Q,A,B,T,h,⟨_,e,p,q⟩,x,y,z⟩ := s
  let label : Fin 5 → Fin 5 := ![idx a,idx b,idx c,3,4]
  have inj : Function.Injective label := by
    have all : ∀ i j k : I, Apart i j k →
        ∀ l r : Fin 5, (![idx i,idx j,idx k,3,4] : Fin 5 → Fin 5) l =
          (![idx i,idx j,idx k,3,4] : Fin 5 → Fin 5) r → l = r := by
      unfold Apart
      decide
    exact fun i j => all a b c h i j
  apply give (profile u w) ![P,Q,A,B,T] _ _ label inj
  · intro i j ne
    unfold label
    fin_cases i <;> fin_cases j <;>
      simp [row,row3,row4,Fin.zero_eta,Fin.reduceFinMk] at ne ⊢ <;>
      unfold OK at * <;> tauto
  · intro i j ne
    unfold Pack at e
    fin_cases i <;> fin_cases j <;> simp [Fin.zero_eta,Fin.reduceFinMk] at ne ⊢ <;>
      tauto
  · intro g
    have l : g ∈ P ∪ Q ∪ A ∪ B ∪ T := by
      rw [e.2.2.2.2.2.2.2.2.2.2]
      exact mem_univ _
    simp only [mem_union] at l
    rcases l with (((k|k)|k)|k)|k
    · exact ⟨0,k⟩
    · exact ⟨1,k⟩
    · exact ⟨2,k⟩
    · exact ⟨3,k⟩
    · exact ⟨4,k⟩
end EfxThreeFree

open EfxThreeFree EfxTwin

theorem efx_twin_three_reserves {m : ℕ} (hm : 3 ≤ m)
    (u : Fin 3 → Fin m → ℝ) (w : Fin m → ℝ)
    (hu : ∀ i x, 0 < u i x) (hw : ∀ x, 0 < w x) (inj : Function.Injective (additive_valuation w))
    (no : ¬ ∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ) :
    ∃ T A B, 0 < EfxTwin.V w T ∧ Cap u w (EfxTwin.V w T) ∧ Minimum u w T A B ∧ Block u A B T ∧
      ∀ i j, i ≠ j → Strong u i j A B T := by
  obtain ⟨T,A,B,h,cap,mn⟩ := start hm hu hw inj
  have bl := blocked hw hu cap (fun s => no (EfxThreeFree.real s)) mn
  exact ⟨T,A,B,h,cap,mn,bl,prescribe hu bl mn.1⟩
