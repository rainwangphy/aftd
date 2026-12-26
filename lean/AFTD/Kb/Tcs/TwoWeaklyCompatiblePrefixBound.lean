import AFTD.Prelude
import AFTD.Kb.Tcs.SplitPrefixTraceCount
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# two_weakly_compatible_prefix_bound

Topic: combinatorics   Node: 20061dfc6bcc

Provenance: helper lemma. OP-3554. The forbidden configuration is from arXiv:2612.01710 §2. Uses the puncture method of Appendix A and the AFTD technique note 2026-12-13-op-2807-3 on sharp cardinalities. The four possible lifts of each prefix cut generalize the sharp example for two_weakly_compatible_square_maximum.

On n ≥ 5 labels let x and y be distinct and orient every split away from y. Assume 2-weak compatibility. If every nonempty prefix and suffix of the remaining n−2 labels in some order occurs as a member both with and without x, then the family has at most (3n²−11n+16)/2 members.
-/

namespace SplitPrefix
open Finset OP2807.Bridge
namespace Lift
variable {n : ℕ} [ord : LinearOrder (Fin n)] {S : Finset (Finset (Fin n))} {x y : Fin n}
    {R : Finset (Fin n)} {I W : Finset (Finset (Fin n))}
    {a b c d e f : Fin n} {A : Finset (Fin n)}

def pin (x y : Fin n) (v : Bool) := if v then x else y

structure Frame (S : Finset (Finset (Fin n))) (x y : Fin n)
    (R : Finset (Fin n)) (I W : Finset (Finset (Fin n))) : Prop where
  ok : split_sides_two_weakly_compatible S
  xy : x ≠ y
  xr : x ∉ R
  yr : y ∉ R
  si : ∀ A ∈ I, A ⊆ R
  sw : ∀ A ∈ W, A ⊆ R
  mi : ∀ A ∈ I, A ∈ S
  mw : ∀ A ∈ W, insert x A ∈ S
  pi : starts R I
  pw : starts R W

namespace Frame
variable (t : Frame S x y R I W)
include t

lemma away (v : Bool) : pin x y v ∉ R := by
  cases v
  · exact t.yr
  · exact t.xr

lemma plain (h : A ∈ I) : Side S A := Or.inl (t.mi _ h)

lemma out (h : A ∈ I) (v : Bool) : pin x y v ∉ A :=
  fun z => t.away v (t.si A h z)

lemma tagged (h : A ∈ W) (v : Bool) :
    ∃ C, Side S C ∧ pin x y v ∈ C ∧ pin x y (!v) ∉ C ∧
      ∀ i ∈ R, (i ∈ C ↔ bit A i = v) := by
  have g : Side S (insert x A) := Or.inl (t.mw _ h)
  have yy : y ∉ insert x A := by
    have u : y ∉ A := fun z => t.yr (t.sw _ h z)
    simp [t.xy.symm,u]
  cases v
  · refine ⟨_,g.flip,mem_compl.mpr yy,?_,?_⟩
    · simp [pin]
    · intro i hi
      simp [ne_of_mem_of_not_mem hi t.xr]
  · refine ⟨_,g,mem_insert_self _ _,yy,?_⟩
    intro i hi
    simp [ne_of_mem_of_not_mem hi t.xr]

lemma middle (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R)
    (ab : @LT.lt (Fin n) ord.toLT a b) (bc : @LT.lt (Fin n) ord.toLT b c) (cd : @LT.lt (Fin n) ord.toLT c d) (v : Bool) :
    ∃ C, Side S C ∧ pin x y v ∈ C ∧ pin x y (!v) ∉ C ∧
      a ∈ C ∧ b ∈ C ∧ c ∉ C ∧ d ∉ C := by
  cases v
  · obtain ⟨C,h,u,w,p⟩ := t.tagged (t.pw c hc).2 false
    exact ⟨C,h,u,w,by simp [p a ha,p b hb,p c hc,p d hd,hc,hd,
      (ab.trans bc).not_ge,bc.not_ge,cd.le]⟩
  · obtain ⟨C,h,u,w,p⟩ := t.tagged (t.pw b hb).1 true
    exact ⟨C,h,u,w,by simp [p a ha,p b hb,p c hc,p d hd,ha,hb,
      ab.le,bc.not_ge,(bc.trans cd).not_ge]⟩

lemma holes : solid R I := by
  intro a ha b hb c hc d hd ab bc cd A h aa da
  obtain ⟨C,sc,xc,yc,ac,bc',cc,dc⟩ := t.middle ha hb hc hd ab bc cd true
  obtain ⟨D,sd,yd,xd,ad,bd,cd',dd⟩ := t.middle ha hb hc hd ab bc cd false
  constructor
  · intro ba
    by_contra ca
    have m := (t.pi c hc).1
    refine four t.ok (a := pin x y true) (b := pin x y false) (c := c) (d := d)
      ab.ne sc sd (t.plain m) (t.plain h)
      ac ad ?_ aa bc' bd ?_ ba
      xc xd (t.out m true) (t.out h true)
      yc yd (t.out m false) (t.out h false)
      cc cd' ?_ ca dc dd ?_ da
    all_goals simp [ha,hb,hc,(ab.trans bc).le,bc.le,cd.not_ge]
  · intro ca
    by_contra ba
    have m := (t.pi b hb).2
    refine four t.ok (a := pin x y true) (b := pin x y false) (c := b) (d := a)
      cd.ne sd.flip sc.flip (t.plain m) (t.plain h)
      (mem_compl.mpr cd') (mem_compl.mpr cc) ?_ ca
      (mem_compl.mpr dd) (mem_compl.mpr dc) ?_ da
      (mem_compl.mpr xd) ?_ (t.out m true) (t.out h true)
      ?_ (mem_compl.mpr yc) (t.out m false) (t.out h false)
      ?_ ?_ ?_ ba ?_ ?_ ?_ aa
    all_goals simp [ha,hb,hc,hd,ab.not_ge,bc.le,(bc.trans cd).le,xc,yd,bd,bc',ad,ac]

lemma opposite (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R)
    (ab : @LT.lt (Fin n) ord.toLT a b) (bc : @LT.lt (Fin n) ord.toLT b c) (cd : @LT.lt (Fin n) ord.toLT c d) (v : Bool)
    (m : reads W [a,b,c,d] [v,!v,!v,v]) (k : reads W [a,b,c,d] [!v,v,v,!v]) : False := by
  obtain ⟨A,hA,r⟩ := m
  obtain ⟨B,hB,s⟩ := k
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at r s
  obtain ⟨C,sc,xc,yc,p⟩ := t.tagged hA (!v)
  obtain ⟨D,sd,yd,xd,q⟩ := t.tagged hB v
  rw [Bool.not_not] at yc
  have l := (t.pi c hc).1
  have u := (t.pi b hb).2
  refine four t.ok (a := pin x y (!v)) (b := pin x y v) (c := a) (d := d)
    bc.ne sc sd (t.plain l) (t.plain u)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    xc xd (t.out l _) (t.out u _) yc yd (t.out l _) (t.out u _)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [p a ha,p b hb,p c hc,p d hd,q a ha,q b hb,q c hc,q d hd,
    r.1,r.2.1,r.2.2.1,r.2.2.2,s.1,s.2.1,s.2.2.1,s.2.2.2,ha,hb,hc,hd,
    ab.not_ge,(ab.trans bc).le,bc.le,(bc.trans cd).le,cd.not_ge]

lemma alternate_left (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R)
    (ab : @LT.lt (Fin n) ord.toLT a b) (bc : @LT.lt (Fin n) ord.toLT b c) (cd : @LT.lt (Fin n) ord.toLT c d) (v : Bool)
    (m : reads W [a,b,c,d] [v,!v,!v,v]) (k : reads W [a,b,c,d] [v,!v,v,!v]) : False := by
  obtain ⟨A,hA,r⟩ := m
  obtain ⟨B,hB,s⟩ := k
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at r s
  obtain ⟨C,sc,xc,yc,p⟩ := t.tagged hA v
  obtain ⟨D,sd,xd,yd,q⟩ := t.tagged hB v
  obtain ⟨E,se,xe,ye,ae,be,ce,de⟩ := t.middle ha hb hc hd ab bc cd v
  have u := (t.pi b hb).2
  refine four t.ok (a := pin x y (!v)) (b := b) (c := c) (d := d)
    (ne_of_mem_of_not_mem ha (t.away v)) (t.plain u).flip se sd sc
    ?_ ae ?_ ?_ (mem_compl.mpr (t.out u v)) xe xd xc
    (mem_compl.mpr (t.out u (!v))) ye yd yc
    ?_ be ?_ ?_ ?_ ce ?_ ?_ ?_ de ?_ ?_
  all_goals simp [p a ha,p b hb,p c hc,p d hd,q a ha,q b hb,q c hc,q d hd,
    r.1,r.2.1,r.2.2.1,r.2.2.2,s.1,s.2.1,s.2.2.1,s.2.2.2,hb,hc,hd,
    ab.not_ge,bc.le,(bc.trans cd).le]

lemma alternate_right (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R)
    (ab : @LT.lt (Fin n) ord.toLT a b) (bc : @LT.lt (Fin n) ord.toLT b c) (cd : @LT.lt (Fin n) ord.toLT c d) (v : Bool)
    (m : reads W [a,b,c,d] [v,!v,!v,v]) (k : reads W [a,b,c,d] [!v,v,!v,v]) : False := by
  obtain ⟨A,hA,r⟩ := m
  obtain ⟨B,hB,s⟩ := k
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at r s
  obtain ⟨C,sc,xc,yc,p⟩ := t.tagged hA v
  obtain ⟨D,sd,xd,yd,q⟩ := t.tagged hB v
  obtain ⟨E,se,ye,xe,ae,be,ce,de⟩ := t.middle ha hb hc hd ab bc cd (!v)
  rw [Bool.not_not] at xe
  have u := (t.pi c hc).1
  refine four t.ok (a := pin x y (!v)) (b := c) (c := b) (d := a)
    (ne_of_mem_of_not_mem hd (t.away v)) (t.plain u).flip se.flip sd sc
    ?_ (mem_compl.mpr de) ?_ ?_ (mem_compl.mpr (t.out u v)) (mem_compl.mpr xe) xd xc
    (mem_compl.mpr (t.out u (!v))) ?_ yd yc
    ?_ (mem_compl.mpr ce) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [p a ha,p b hb,p c hc,p d hd,q a ha,q b hb,q c hc,q d hd,
    r.1,r.2.1,r.2.2.1,r.2.2.2,s.1,s.2.1,s.2.2.1,s.2.2.2,ha,hb,hc,
    (ab.trans bc).le,bc.le,cd.not_ge,ye,be,ae]

lemma pairs : clean R W := by
  intro a ha b hb c hc d hd ab bc cd A hA B hB
  intro i j k l r
  let v := bit A a
  have m : reads W [a,b,c,d] [v,!v,!v,v] := by
    refine ⟨_,hA,?_⟩
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true,v]
    grind
  have p : bit B b = !bit B a := by grind
  have q : bit B c = !bit B d := by grind
  by_cases u : bit B a = v
  · by_cases g : bit B d = v
    · exact ⟨u.symm,u.trans g.symm⟩
    · have f : bit B d = !v := by grind
      exact (t.alternate_left ha hb hc hd ab bc cd v m
        ⟨B,hB,by simp [p,q,u,f]⟩).elim
  · have w : bit B a = !v := by grind
    by_cases g : bit B d = v
    · exact (t.alternate_right ha hb hc hd ab bc cd v m
        ⟨B,hB,by simp [p,q,w,g]⟩).elim
    · have f : bit B d = !v := by grind
      exact (t.opposite ha hb hc hd ab bc cd v m
        ⟨B,hB,by simp [p,q,w,f]⟩).elim

lemma five (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R) (he : e ∈ R)
    (bd : b ≠ d)
    (g : reads I [a,b,c,d,e] [false,true,true,true,false]) (v : Bool)
    (u : reads W [a,b,c,d,e] [v,!v,v,!v,!v])
    (w : reads W [a,b,c,d,e] [!v,v,!v,v,!v])
    (z : reads W [a,b,c,d,e] [!v,!v,v,!v,v]) : False := by
  obtain ⟨D,hD,h⟩ := g
  obtain ⟨J,hJ,r⟩ := u
  obtain ⟨K,hK,s⟩ := w
  obtain ⟨L,hL,m⟩ := z
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at r s m
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true,bit_true,bit_false] at h
  obtain ⟨A,sa,_,xa,p⟩ := t.tagged hJ (!v)
  obtain ⟨B,sb,xb,_,q⟩ := t.tagged hK v
  obtain ⟨C,sc,_,xc,l⟩ := t.tagged hL (!v)
  rw [Bool.not_not] at xa xc
  have ra : a ∉ A ∧ b ∈ A ∧ c ∉ A ∧ d ∈ A ∧ e ∈ A := by
    simp [p a ha,p b hb,p c hc,p d hd,p e he,r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2]
  have rb : a ∉ B ∧ b ∈ B ∧ c ∉ B ∧ d ∈ B ∧ e ∉ B := by
    simp [q a ha,q b hb,q c hc,q d hd,q e he,s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2]
  have rc : a ∈ C ∧ b ∈ C ∧ c ∉ C ∧ d ∈ C ∧ e ∉ C := by
    simp [l a ha,l b hb,l c hc,l d hd,l e he,m.1,m.2.1,m.2.2.1,m.2.2.2.1,m.2.2.2.2]
  obtain ⟨aa,ba,ca,da,ea⟩ := ra
  obtain ⟨ab,bb,cb,db,eb⟩ := rb
  obtain ⟨ac,bc,cc,dc,ec⟩ := rc
  obtain ⟨ad,bd',cd,dd,ed⟩ := h
  exact four t.ok bd sa sb sc (t.plain hD)
    ba bb bc bd' da db dc dd
    ea eb ec ed xa xb xc (t.out hD v)
    aa ab ac ad ca cb cc cd

lemma six (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R) (he : e ∈ R)
    (hf : f ∈ R) (cd : c ≠ d)
    (g : reads I [a,b,c,d,e,f] [false,true,true,true,false,false])
    (h : reads I [a,b,c,d,e,f] [false,false,true,true,true,false]) (v : Bool)
    (u : reads W [a,b,c,d,e,f] [v,v,!v,!v,v,!v])
    (w : reads W [a,b,c,d,e,f] [!v,v,!v,!v,v,v]) : False := by
  obtain ⟨C,hC,i⟩ := g
  obtain ⟨D,hD,j⟩ := h
  obtain ⟨J,hJ,r⟩ := u
  obtain ⟨K,hK,s⟩ := w
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at r s
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true,bit_true,bit_false] at i j
  obtain ⟨A,sa,_,_,p⟩ := t.tagged hJ (!v)
  obtain ⟨B,sb,_,_,q⟩ := t.tagged hK (!v)
  have ra : a ∉ A ∧ b ∉ A ∧ c ∈ A ∧ d ∈ A ∧ e ∉ A ∧ f ∈ A := by
    simp [p a ha,p b hb,p c hc,p d hd,p e he,p f hf,
      r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2]
  have rb : a ∈ B ∧ b ∉ B ∧ c ∈ B ∧ d ∈ B ∧ e ∉ B ∧ f ∉ B := by
    simp [q a ha,q b hb,q c hc,q d hd,q e he,q f hf,
      s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2]
  obtain ⟨aa,ba,ca,da,ea,fa⟩ := ra
  obtain ⟨ab,bb,cb,db,eb,fb⟩ := rb
  obtain ⟨ac,bc,cc,dc,ec,fc⟩ := i
  obtain ⟨ad,bd,cd',dd,ed,fd⟩ := j
  exact four t.ok cd sa sb (t.plain hC) (t.plain hD)
    ca cb cc cd' da db dc dd
    fa fb fc fd aa ab ac ad
    ba bb bc bd ea eb ec ed

lemma valid : Valid R I W := by
  refine ⟨t.si,t.sw,t.holes,t.pairs,?_,?_⟩
  · intro a ha b hb c hc d hd e he _ bc cd _
    exact t.five ha hb hc hd he (bc.trans cd).ne
  · intro a ha b hb c hc d hd e he f hf _ _ cd _ _
    exact t.six ha hb hc hd he hf cd.ne

end Frame
end Lift

lemma valid_of_prefix {n : ℕ} [ord : LinearOrder (Fin n)] {S : Finset (Finset (Fin n))} {x y : Fin n}
    {R : Finset (Fin n)} {I W : Finset (Finset (Fin n))}
    (hs : split_sides_two_weakly_compatible S) (xy : x ≠ y) (hy : ∀ B ∈ S, y ∉ B)
    (hr : R = (univ.erase x).erase y) (hi : I = S.filter (fun B => x ∉ B))
    (hw : W = (S.filter (fun B => x ∈ B)).image (fun B => B.erase x))
    (pi : starts R I) (pw : starts R W) : Valid R I W := by
  apply Lift.Frame.valid (S := S) (x := x) (y := y)
  refine ⟨hs,xy,by simp [hr],by simp [hr],?_,?_,?_,?_,pi,pw⟩
  · intro A hA i h
    rw [hi] at hA
    obtain ⟨z,u⟩ := mem_filter.mp hA
    rw [hr]
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem h (hy _ z),
      mem_erase.mpr ⟨ne_of_mem_of_not_mem h u,mem_univ _⟩⟩
  · intro A hA i h
    rw [hw] at hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    obtain ⟨z,u⟩ := mem_erase.mp h
    rw [hr]
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem u (hy _ (mem_filter.mp hB).1),
      mem_erase.mpr ⟨z,mem_univ _⟩⟩
  · intro A hA
    rw [hi] at hA
    exact (mem_filter.mp hA).1
  · intro A hA
    rw [hw] at hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    obtain ⟨z,u⟩ := mem_filter.mp hB
    rwa [insert_erase u]

end SplitPrefix

namespace SplitPrefix
open Finset
variable {n : ℕ} [ord : LinearOrder (Fin n)]

lemma pref_bound (hn : 5 ≤ n) (S : Finset (Finset (Fin n))) (x y : Fin n)
    (xy : x ≠ y) (hy : ∀ B ∈ S, y ∉ B) (hs : split_sides_two_weakly_compatible S)
    (R : Finset (Fin n)) (hr : R = (univ.erase x).erase y)
    (pi : starts R (S.filter (fun B => x ∉ B)))
    (pw : starts R ((S.filter (fun B => x ∈ B)).image (fun B => B.erase x))) :
    S.card ≤ (3*n^2 - 11*n + 16)/2 := by
  let I := S.filter (fun B => x ∉ B)
  let W := (S.filter (fun B => x ∈ B)).image (fun B => B.erase x)
  have rc : R.card + 2 = n := by
    rw [hr,card_erase_of_mem (by simp [xy.symm]),card_erase_of_mem (mem_univ _)]
    simp
    omega
  have m : Valid R I W := valid_of_prefix hs xy hy hr rfl rfl pi pw
  have k := count m (by omega)
  have e : W.card = (S.filter (fun B => x ∈ B)).card := by
    apply card_image_of_injOn
    intro A ha B hb eq
    exact (insert_erase (mem_filter.mp ha).2).symm.trans
      ((congrArg (insert x) eq).trans (insert_erase (mem_filter.mp hb).2))
  have q : W.card + I.card = S.card := by rw [e]; exact card_filter_add_card_filter_not (s := S) (fun B => x ∈ B)
  have w : 3*n^2 + 16 = 3*R.card^2 + R.card + 6 + 11*n := by
    generalize R.card = m at rc ⊢
    rw [←rc]
    ring
  omega

end SplitPrefix

theorem two_weakly_compatible_prefix_bound {n : ℕ} (hn : 5 ≤ n)
    (S : Finset (Finset (Fin n))) (x y : Fin n) (xy : x ≠ y)
    (hy : ∀ B ∈ S, y ∉ B) (hs : split_sides_two_weakly_compatible S)
    (R : Finset (Fin n)) (hr : R = (Finset.univ.erase x).erase y)
    (o : LinearOrder (Fin n))
    (pi : @SplitPrefix.starts (Fin n) o R (S.filter (fun B => x ∉ B)))
    (pw : @SplitPrefix.starts (Fin n) o R ((S.filter (fun B => x ∈ B)).image (fun B => B.erase x))) :
    S.card ≤ (3*n^2 - 11*n + 16)/2 := by
  exact @SplitPrefix.pref_bound n o hn S x y xy hy hs R hr pi pw
